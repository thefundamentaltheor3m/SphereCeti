#!/usr/bin/env python3
"""Predict, per rubric, whether a review verdict could carry forward to current main (experiment).

Read-only and advisory: it never posts, approves, merges or labels, and it changes neither what
counts as an official 10/10 nor what the merge controller accepts. Today's rule (option 2 and the
update-branch carry-over in `tools/project/sphereceti/carry_over.py`) re-reviews every rubric when
any review input, including any library file, changed on main since the review. This script
predicts which rubrics would actually need that re-review, and records the prediction so it can be
compared with the next official record. The design, the per-rubric classification and the
comparison protocol are in docs/infrastructure/carry-over-experiment.md.

It lives under scripts/, which is not a review input, so landing or changing it never forces a
re-review under today's rule. The fresh trusted build and audit of the exact merge result stay
required whatever it predicts.

    python3 scripts/carry_over_predict.py predict --pr 243 [--json] [--append]
    python3 scripts/carry_over_predict.py compare --pr 243 [--record COMMENT] [--json] [--append]

GitHub is read with GET requests only. Git objects come from --source-repo when it has them, else
from a source cache that fetches main and refs/pull/N/head (as `sphereceti merge-observe` does).
Nothing is written unless --append is given, and then only one line to the log.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools' / 'project'))

from sphereceti.carry_over import GitSource, carry, changed_inputs, input_category, rows  # noqa: E402
from sphereceti.gate import GateError, git  # noqa: E402
from sphereceti.local_review import RUBRICS, has_commit  # noqa: E402
from sphereceti.review_records import RecordError, canonical, rubric_section  # noqa: E402
from sphereceti.review_resources import digest  # noqa: E402

SCHEMA = 'sphereceti.carry-over-experiment/v1'
LOG = ROOT / 'docs' / 'infrastructure' / 'carry-over-experiment' / 'log.jsonl'

WIDER, CLOSURE = 'wider-library', 'closure-only'
# Read from the effective prompts (rubrics/*.md, with project/*.md replacing their namesakes); the
# reasons, with quotations, are in the doc's table. A wider-library rubric reruns whenever a library
# file outside the PR's import closure changed on main; a closure-only rubric carries when the PR's
# own diff, the rubric and the PR's transitive import closure are all unchanged.
CLASSES = {
    'correctness': CLOSURE,
    'reuse': WIDER,
    'scope': WIDER,
    'attribution': CLOSURE,
    'api-design': WIDER,
    'generality': WIDER,
    'placement': WIDER,
    'naming': CLOSURE,
    'documentation': CLOSURE,
    'proof-quality': CLOSURE,
}
# The effective rubrics that classification was read from. For any other rubric text it is
# unreviewed, so every rubric is predicted to rerun until a maintainer re-reads the prompts and
# updates CLASSES, this digest and the doc's table together.
CLASSIFIED_RUBRICS_DIGEST = '37cfd5b578a0caa02c6064b319ddca85084ad322f5049ae1b53e3f042956d0de'
LIBRARY = ('library', 'library root')  # carry_over.input_category's library categories
VERDICTS = ('approve', 'request_changes', 'block')
SHOWN = 5  # paths named per reason
OVERLAYS = ('tools/review/rubrics/', 'tools/review/project/')  # later prefixes replace namesakes


class HeaderError(ValueError):
    """A Lean header this reader cannot parse exactly; the prediction then reruns everything."""


# Lean's module header (Lean/Parser/Module/Syntax.lean in the pinned toolchain): an optional
# `module`, an optional `prelude`, then one `[public] [meta] import [all] Name` per import. Spaces
# and `--` or nested `/- -/` comments separate tokens; a doc comment (`/--`, `/-!`) is a command and
# ends the header, as does any other token.
PART = r"(?:«[^»\n]*»|[^\W\d][\w'!?]*)"
NAME = re.compile(PART + r"(?:\." + PART + r")*")
SPACE = re.compile(r"\s+")


def _skip(text, pos):
    while True:
        space = SPACE.match(text, pos)
        if space:
            pos = space.end()
        if text.startswith('--', pos):
            end = text.find('\n', pos)
            pos = len(text) if end < 0 else end
        elif text.startswith('/-', pos) and not text.startswith(('/--', '/-!'), pos):
            depth, pos = 1, pos + 2
            while depth:
                opened, closed = text.find('/-', pos), text.find('-/', pos)
                if closed < 0:
                    raise HeaderError('unterminated block comment in the header')
                if 0 <= opened < closed:
                    depth, pos = depth + 1, opened + 2
                else:
                    depth, pos = depth - 1, closed + 2
        else:
            return pos


def _word(text, pos):
    """(name, end of the name, start of the next token); (None, pos, pos) when no name starts here."""
    match = NAME.match(text, pos)
    if not match:
        return None, pos, pos
    return match.group(), match.end(), _skip(text, match.end())


def header_imports(text):
    """The module names a Lean file's header imports, in order. HeaderError when the header is not
    one this reader parses exactly, such as an import without a name or a partial name `Foo.`, or
    when an import line follows the point where it stopped (Lean would reject that file, or this
    reader stopped early; either way the closure is not trusted)."""
    if text.startswith('﻿'):
        raise HeaderError('a byte-order mark before the header')
    found, end = _header(text)
    late = LATE_IMPORT.search(text, end)
    if late:
        raise HeaderError(f'an import line after the header: {late.group().strip()[:80]}')
    return found


# A capitalized module name, so prose such as "import of" in a later docstring is not mistaken for one.
LATE_IMPORT = re.compile(r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?[A-Z«][^\n]*", re.M)


def _header(text):
    """(imports, position where the header ends)."""
    pos = _skip(text, 0)
    token, _, after = _word(text, pos)
    if token == 'module':
        pos = after
        token, _, after = _word(text, pos)
    if token == 'prelude':
        pos = after
    found = []
    while True:
        token, _, after = _word(text, pos)
        if token == 'public':
            token, _, after = _word(text, after)
        if token == 'meta':
            token, _, after = _word(text, after)
        if token != 'import':
            return found, pos  # `public section`, a doc comment or a command: the header has ended
        name, end, after = _word(text, after)
        if name == 'all':
            name, end, after = _word(text, after)
        if name is None:
            raise HeaderError('an import without a module name')
        if text.startswith('.', end):
            raise HeaderError(f'a partial module name {name}.')
        found.append(name)
        pos = after


def module_path(name):
    """`SphereCeti.E8.Lattice` -> `SphereCeti/E8/Lattice.lean` (guillemets removed)."""
    return '/'.join(part.strip('«»') for part in re.findall(PART, name)) + '.lean'


def read_blob(repo, oid, cache):
    if oid not in cache:
        cache[oid] = git(repo, 'cat-file', 'blob', oid)
    return cache[oid]


def import_closure(repo, entries, seeds, cache):
    """Local Lean files reachable from `seeds` through header imports, in the tree `entries`
    (path -> (mode, oid)), read from the Lean `import` lines; Lean is not run.

    Returns {'files': {path: oid}, 'external': [module], 'problems': [reason]}. A module is local when
    its first component is the top-level name of a Lean file or directory in the tree (SphereCeti,
    SphereCetiRoadmap, ...); a local import that names no file, an unreadable file or an unparseable
    header is a problem, and any problem makes the closure unknown. Other modules (Mathlib, TauCeti,
    Lean's own) are external: their content is fixed by the dependency pins, compared separately.
    """
    roots = {path.split('/', 1)[0].removesuffix('.lean') for path in entries if path.endswith('.lean')}
    files, external, problems = {}, set(), []
    queue = sorted(set(seeds), reverse=True)
    while queue:
        path = queue.pop()
        if path in files or path not in entries:
            continue  # a seed the PR deletes has no imports; a missing import is reported below
        files[path] = entries[path][1]
        try:
            names = header_imports(read_blob(repo, entries[path][1], cache).decode('utf-8'))
        except (HeaderError, UnicodeDecodeError, GateError) as error:
            problems.append(f'{path}: {error}')
            continue
        for name in names:
            target = module_path(name)
            if target in entries:
                queue.append(target)
            elif re.findall(PART, name)[0].strip('«»') in roots:
                problems.append(f'{path} imports {name}, but {target} is not in the tree')
            else:
                external.add(name)
    return {'files': dict(sorted(files.items())), 'external': sorted(external), 'problems': problems}


def effective_rubrics_digest(repo, entries, cache):
    """The record's effective_rubrics_digest, recomputed from a tree as review_resources.stage_engine
    computes it from the installed bundle: rubrics/, then project/ overlays replacing namesakes."""
    effective = {}
    for prefix in OVERLAYS:
        for path, (_, oid) in sorted(entries.items()):
            if path.startswith(prefix):
                effective[path.removeprefix(prefix)] = read_blob(repo, oid, cache)
    if not effective:
        raise ValueError('the tree has no rubrics')
    return digest(effective)


def overlay(entries, change):
    """The tree that lands: current main with the PR's own change (carry_over.rows) applied."""
    merged = dict(entries)
    for path, _, _, mode, oid in change:
        if oid:
            merged[path] = (mode, oid)
        else:
            merged.pop(path, None)
    return merged


def shown(paths):
    paths = sorted(paths)
    return ', '.join(paths[:SHOWN]) + (f' (and {len(paths) - SHOWN} more)' if len(paths) > SHOWN else '')


def own_change(repo, source, record, head, main):
    """Is the PR's own change still the reviewed one? Same head: the change from the record's diff
    base equals the change against current main. New head: carry_over's conditions 1 (only
    update-branch merges of main follow the reviewed head) and 2 (the same change), unchanged."""
    out = {'same': False, 'reason': None, 'rows': [], 'via': []}
    h1 = record['head']
    if not has_commit(repo, h1):
        out['reason'] = (f'the reviewed head {h1[:12]} is not in the fetched history of the current head '
                         f'{head[:12]} (for example after a force-push)')
        return out
    try:
        if h1 == head:
            reviewed = rows(source, record['diff_base'], h1)
            now = rows(source, source.merge_base(main, head), head)
            if reviewed != now:
                before, after = {r[0]: r for r in reviewed}, {r[0]: r for r in now}
                out['reason'] = 'the change against current main differs from the reviewed change: ' + shown(
                    p for p in before.keys() | after.keys() if before.get(p) != after.get(p))
                return out
        else:
            # Current main as the only review revision makes carry's condition 3 (no review input
            # changed) vacuous: this experiment replaces exactly that condition, per rubric.
            result = carry(source, h1, head, main, [main])
            if not result['carried']:
                out['reason'] = result['reason']
                return out
            out['via'] = [m['merge'] for m in result['via']]
            now = rows(source, source.merge_base(main, head), head)
    except (RecordError, GateError, ValueError, KeyError, TypeError) as error:
        out['reason'] = f'the change could not be compared ({error})'
        return out
    out.update(same=True, rows=now)
    return out


def main_changes(source, record, main):
    """Every path changed between the review's revisions (tooling, diff base, base) and current main,
    with carry_over.input_category's category (None: not a review input)."""
    changed = {}
    for revision in dict.fromkeys((record['tooling_revision'], record['diff_base'], record['base'])):
        for row in rows(source, revision, main):
            changed[row[0]] = input_category(row[0])
    return dict(sorted(changed.items()))


def sha256(text):
    return hashlib.sha256(text.encode()).hexdigest()


def predict(repo, record, *, main, head, description=None, classified=None):
    """Per-rubric prediction for `record` (a parsed official review record) at current `main` and
    current PR `head`, from Git objects in `repo`. `description` is the PR's current title and body
    joined as the review binds them; None means it is unknown. Never raises for an ordinary rerun:
    any input that cannot be computed is a reason for every rubric to rerun."""
    repo, source, cache = Path(repo), GitSource(repo), {}
    classified = classified or CLASSIFIED_RUBRICS_DIGEST
    everything = []  # reasons for which every rubric reruns
    out = {'schema': SCHEMA, 'kind': 'prediction', 'repository': record['repository'], 'pr': record['pr'],
           'record': {k: record[k] for k in ('record_id', 'head', 'base', 'diff_base', 'tooling_revision')},
           'current': {'head': head, 'main': main}}

    own = own_change(repo, source, record, head, main)
    if not own['same']:
        everything.append(f"the PR's own diff changed: {own['reason']}")
    pr_paths = {r[0] for r in own['rows']}
    out['own_change'] = {'same': own['same'], 'reason': own['reason'], 'paths': sorted(pr_paths),
                         'update_merges': own['via']}

    rubrics_now = None
    try:
        rubrics_now = effective_rubrics_digest(repo, source.tree(main), cache)
    except (GateError, ValueError) as error:
        everything.append(f'the effective rubrics at current main could not be read ({error})')
    if rubrics_now is not None and rubrics_now != record['effective_rubrics_digest']:
        everything.append(f"the effective rubrics changed since the review ({record['effective_rubrics_digest'][:12]} "
                          f'then, {rubrics_now[:12]} now)')
    if rubrics_now is not None and rubrics_now != classified:
        everything.append(f'the rubric classification was read from other rubric text ({classified[:12]}, not '
                          f'{rubrics_now[:12]}); re-read the prompts and update it')
    out['rubrics_digest'] = {'record': record['effective_rubrics_digest'], 'main': rubrics_now,
                             'classified': classified}

    if description is None:
        everything.append('the PR description could not be compared with the reviewed one')
    elif sha256(description) != record['description_digest']:
        everything.append('the PR description changed since the review')

    changed = {}
    try:
        changed = main_changes(source, record, main)
    except (GateError, RecordError, ValueError) as error:
        everything.append(f'the changes on main since the review could not be listed ({error})')
    library = sorted(p for p, c in changed.items() if c in LIBRARY)
    others = {}
    for path, category in changed.items():
        if category is not None and category not in LIBRARY:
            others.setdefault(category, []).append(path)
    for category, paths in sorted(others.items()):
        everything.append(f'{category} changed on main since the review: {shown(paths)}')
    overlap = sorted(pr_paths & set(changed))
    if overlap:
        everything.append(f'main changed a file the PR also changes: {shown(overlap)}')

    closure, in_closure, closure_changed = None, set(), []
    if own['same']:
        seeds = sorted(p for p in pr_paths if p.endswith('.lean'))
        try:
            then = import_closure(repo, source.tree(record['head']), seeds, cache)
            now = import_closure(repo, overlay(source.tree(main), own['rows']), seeds, cache)
        except (GateError, ValueError) as error:
            then = now = {'files': {}, 'external': [], 'problems': [f'the trees could not be read ({error})']}
        problems = then['problems'] + [p for p in now['problems'] if p not in then['problems']]
        if problems:
            everything.append('the import closure could not be computed: ' + '; '.join(problems[:SHOWN]))
        else:
            in_closure = then['files'].keys() | now['files'].keys()
            closure_changed = sorted(p for p in in_closure if then['files'].get(p) != now['files'].get(p))
            if then['external'] != now['external']:
                closure_changed.append('its external imports')
        closure = {'seeds': seeds, 'local_modules': len(now['files']), 'files': sorted(in_closure),
                   'external': now['external'], 'changed': closure_changed, 'problems': problems}
    out['closure'] = closure
    inside = sorted(p for p in library if p in in_closure)
    outside = sorted(p for p in library if p not in in_closure and p not in pr_paths)
    out['main_changes'] = {'library_in_closure': inside, 'library_outside_closure': outside,
                           'other_inputs': {k: sorted(v) for k, v in sorted(others.items())},
                           'not_review_inputs': sorted(p for p, c in changed.items() if c is None)}

    closure_reasons = [f"the PR's import closure changed: {shown(closure_changed)}"] if closure_changed else []
    out['rubrics'] = {}
    for rubric in RUBRICS:
        kind = CLASSES.get(rubric)
        verdict = record['verdicts'].get(rubric)
        reasons = list(everything) + closure_reasons
        if kind is None:
            reasons.append('this rubric is not classified')
        if verdict not in VERDICTS:
            reasons.append(f'the record has no verdict to carry ({verdict})')
        if kind == WIDER and outside and not everything:
            reasons.append(f'library changed on main outside the import closure: {shown(outside)}')
        if not reasons:
            reasons.append("the PR's own diff, the rubric and the import closure "
                           f"({len(in_closure)} local modules) are unchanged"
                           + (f'; the library changes on main are outside the closure: {shown(outside)}'
                              if outside else ''))
        rerun = bool(everything or closure_reasons or kind is None or verdict not in VERDICTS
                     or (kind == WIDER and outside))
        out['rubrics'][rubric] = {'class': kind, 'verdict': verdict, 'prediction': 'rerun' if rerun else 'carry',
                                  'reasons': reasons}
    out['rerun'] = [r for r in RUBRICS if out['rubrics'][r]['prediction'] == 'rerun']
    out['carry'] = [r for r in RUBRICS if out['rubrics'][r]['prediction'] == 'carry']
    out['everything_reruns'] = everything
    out['today'] = todays_rule(source, record, own, main, description, rubrics_now)
    return out


def todays_rule(source, record, own, main, description, rubrics_now):
    """What the official rule requires: everything or nothing. The change must be the same (and,
    for a new head, reached by update-branch merges only), no review input may have changed on main
    since the record's tooling revision, and the record's bindings must still hold; the controller
    reports the same `<category> changed on main since the review: ...` reasons."""
    reasons = [] if own['same'] else [own['reason']]
    try:
        inputs, _ = changed_inputs(source, record['tooling_revision'], main)
        reasons += [f"{name} changed on main since the review: {', '.join(paths[:5])}"
                    + (' ...' if len(paths) > 5 else '') for name, paths in inputs.items()]
    except (GateError, RecordError, ValueError) as error:
        reasons.append(f'the review inputs could not be compared with current main ({error})')
    if description is None or sha256(description) != record['description_digest']:
        reasons.append('stale description_digest')
    if rubrics_now != record['effective_rubrics_digest']:
        reasons.append('stale effective_rubrics_digest')
    return {'requires': 'everything' if reasons else 'nothing', 'reasons': reasons}


# Comparison with the next official record.

def findings(body, rubric):
    """The rendered findings of `rubric` in a record body, whitespace-normalized; None when the
    record omitted its details to fit GitHub's size limit (then they are unknown)."""
    if 'Reasoning and evidence are omitted' in body:
        return None
    section = rubric_section(body, rubric)
    blocks = re.split(r'^\*\*Finding \d+\*\*[^\n]*\n', section, flags=re.M)[1:]
    out = []
    for block in blocks:
        issue = re.search(r'^- \*\*Issue:\*\*(.*)$', block, re.M)
        out.append(' '.join((issue.group(1) if issue else block).split()))
    return out


def compare(prediction, old_body, new_record, new_body, costs=None):
    """Per rubric: did a rubric predicted `carry` change verdict or gain findings (a missed finding)?
    And what would carrying have saved, from `costs` ({rubric: {cost_usd, duration_s}})?"""
    notes = []
    if new_record['head'] != prediction['current']['head']:
        notes.append(f"the new record reviews head {new_record['head'][:12]}, not the predicted head "
                     f"{prediction['current']['head'][:12]}")
    if new_record['tooling_revision'] != prediction['current']['main']:
        notes.append(f"the new review ran at main {new_record['tooling_revision'][:12]}, not the predicted main "
                     f"{prediction['current']['main'][:12]}; its inputs may differ from the predicted ones")
    out = {'schema': SCHEMA, 'kind': 'comparison', 'repository': prediction['repository'], 'pr': prediction['pr'],
           'prediction': prediction.get('id'), 'new_record': {k: new_record[k] for k in
                                                             ('record_id', 'head', 'tooling_revision')},
           'comparable': not notes, 'notes': notes, 'rubrics': {}}
    for rubric in RUBRICS:
        predicted = prediction['rubrics'][rubric]
        before, after = predicted['verdict'], new_record['verdicts'].get(rubric)
        old, new = findings(old_body, rubric), findings(new_body, rubric)
        added = None if old is None or new is None else [f for f in new if f not in old]
        changed = before != after or bool(added)
        if predicted['prediction'] == 'carry':
            outcome = 'missed' if changed else 'confirmed' if added is not None else 'unknown'
        else:
            outcome = 'rerun_changed' if changed else 'rerun_unchanged' if added is not None else 'unknown'
        out['rubrics'][rubric] = {'prediction': predicted['prediction'], 'class': predicted['class'],
                                  'verdict_before': before, 'verdict_after': after, 'new_findings': added,
                                  'outcome': outcome}
    out['missed'] = [r for r in RUBRICS if out['rubrics'][r]['outcome'] == 'missed']
    carried = [r for r in RUBRICS if out['rubrics'][r]['prediction'] == 'carry']
    out['saved'] = savings(carried, costs)
    return out


def savings(rubrics, costs):
    """Rubric runs, cost and time a carry of `rubrics` would have saved; None where unknown."""
    known = [costs[r] for r in rubrics if costs and r in costs]
    total = lambda key: (round(sum(c[key] for c in known), 6)
                         if len(known) == len(rubrics) and all(c.get(key) is not None for c in known) else None)
    return {'rubrics': list(rubrics), 'runs': len(rubrics), 'cost_usd': total('cost_usd'),
            'duration_s': total('duration_s')}


def run_costs(storage, repository, record):
    """Per-rubric cost and time from the operator's state directory: the local run whose record is
    this record ('record'), else the newest complete local run of the same PR ('estimate'), else None.
    Only the run's id is reported, never a local path."""
    runs = Path(storage).expanduser() / repository.replace('/', '__') / 'runs'
    if not runs.is_dir():
        return None
    chosen, newest = None, None
    for directory in sorted(p for p in runs.iterdir() if p.is_dir()):
        try:
            if json.loads((directory / 'record.json').read_text()).get('record_id') == record['record_id']:
                chosen = (directory, record['head'], 'record')
                break
        except (OSError, ValueError, AttributeError):
            pass
        try:
            result = json.loads((directory / 'result.json').read_text())
        except (OSError, ValueError):
            continue
        if (isinstance(result, dict) and result.get('pr') == record['pr'] and result.get('completion') == 'complete'
                and (newest is None or str(result.get('finished_at')) > newest[0])):
            newest = (str(result.get('finished_at')), directory, result.get('head'))
    if chosen is None and newest is not None:
        chosen = (newest[1], newest[2], 'estimate')
    if chosen is None:
        return None
    directory, head, source = chosen
    per = {}
    for path in sorted((directory / 'engine-archive' / 'records' / 'runs' / str(record['pr'])).glob('*.json')):
        try:
            run = json.loads(path.read_text())
        except (OSError, ValueError):
            continue
        if not isinstance(run, dict) or run.get('head_sha') != head or run.get('rubric') not in RUBRICS:
            continue
        item = per.setdefault(run['rubric'], {'cost_usd': 0.0, 'duration_s': 0.0})
        for key in ('cost_usd', 'duration_s'):
            value = run.get(key)
            item[key] = None if item[key] is None or not isinstance(value, (int, float)) else round(item[key] + value, 6)
    return {'source': source, 'run': directory.name, 'head': head, 'rubrics': per} if per else None


# The log and the command line.

def entry_id(entry):
    return hashlib.sha256(canonical({k: v for k, v in entry.items() if k != 'id'}).encode()).hexdigest()[:16]


def append(path, entry):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('a') as handle:
        handle.write(json.dumps(entry, sort_keys=True, ensure_ascii=False) + '\n')


def read_log(path):
    if not path.is_file():
        return []
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def render(result):
    current = result['current']
    lines = [f"PR #{result['pr']}: per-rubric carry-over prediction (experiment; the official rule is unchanged)",
             f"Official record {result.get('record_comment', '?')} on head {result['record']['head'][:7]} "
             f"(main {result['record']['tooling_revision'][:7]}) -> head {current['head'][:7]}, main {current['main'][:7]}."]
    if result['closure'] is not None:
        c = result['closure']
        lines.append(f"Import closure of {len(c['seeds'])} changed Lean file(s): {c['local_modules']} local modules, "
                     f"{len(c['external'])} external modules (fixed by the dependency pins).")
    for reason in result['everything_reruns']:
        lines.append(f'Every rubric reruns: {reason}')
    lines.append('')
    width = max(len(r) for r in RUBRICS)
    for rubric in RUBRICS:
        item = result['rubrics'][rubric]
        reasons = [r for r in item['reasons'] if r not in result['everything_reruns']] or ['every rubric reruns (above)']
        lines.append(f"  {rubric:<{width}}  {item['class'] or '?':<13}  {item['prediction']:<5}  " + '; '.join(reasons))
    lines.append('')
    lines.append(f"Prediction: rerun {len(result['rerun'])} of {len(RUBRICS)}"
                 + (f" ({', '.join(result['rerun'])})" if result['rerun'] else '')
                 + f"; carry {len(result['carry'])}" + (f" ({', '.join(result['carry'])})" if result['carry'] else '') + '.')
    today = result['today']
    lines.append(f"Today's rule: rerun {today['requires']}" + (f" ({'; '.join(today['reasons'])})" if today['reasons'] else '') + '.')
    estimate = result.get('estimate')
    if estimate and estimate.get('saved') and result['carry']:
        saved = estimate['saved']
        lines.append(f"Carrying would save {saved['runs']} rubric runs"
                     + (f", about ${saved['cost_usd']:.2f}" if saved['cost_usd'] is not None else '')
                     + (f" and {saved['duration_s']:.0f} s" if saved['duration_s'] is not None else '')
                     + f" (per-rubric costs from local run {estimate['run']}, {estimate['source']}).")
    lines.append('Unchanged: the fresh trusted build and audit of the exact merge result are required whatever this predicts.')
    return '\n'.join(lines)


def render_comparison(result):
    lines = [f"PR #{result['pr']}: prediction {result['prediction']} against record {result['new_record']['record_id'][:12]}"
             + ('' if result['comparable'] else ' (not directly comparable: ' + '; '.join(result['notes']) + ')')]
    for rubric in RUBRICS:
        item = result['rubrics'][rubric]
        added = item['new_findings']
        lines.append(f"  {rubric:<14} {item['prediction']:<5} {item['verdict_before']} -> {item['verdict_after']}"
                     f"  new findings: {'unknown' if added is None else len(added)}  {item['outcome']}")
    saved = result['saved']
    lines.append(f"Missed: {', '.join(result['missed']) or 'none'}. Carrying would have saved {saved['runs']} rubric runs"
                 + (f", ${saved['cost_usd']:.2f}" if saved['cost_usd'] is not None else ', cost unknown')
                 + (f", {saved['duration_s']:.0f} s." if saved['duration_s'] is not None else ', time unknown.'))
    return '\n'.join(lines)


class Context:
    """GET-only reads of the PR, current main and the PR's comments, and a Git store holding them."""

    def __init__(self, args):
        from sphereceti.config import parse_operator, parse_policy, parse_project, resource_text
        from sphereceti.gate import blob, tree
        from sphereceti.local_review import pull_source
        from sphereceti.merge_observation import Reader
        self.project = parse_project(resource_text('sphereceti.toml'))
        self.repository = self.project.repository
        client = self.client = Reader(self.repository)
        pr = client.call(f'repos/{self.repository}/pulls/{args.pr}')
        if pr.get('number') != args.pr or pr['base']['repo']['full_name'] != self.repository:
            raise RecordError('GitHub returned another repository or PR')
        self.pr, self.head = pr, pr['head']['sha']
        self.description = pr['title'] + '\n\n' + (pr['body'] or '')
        self.main = client.call(f'repos/{self.repository}/commits/{self.project.default_branch}')['sha']
        cache = args.cache_dir.expanduser().absolute()
        cache.mkdir(parents=True, exist_ok=True)
        self.repo = pull_source(args.source_repo, cache / 'SphereCeti.git', f'https://github.com/{self.repository}',
                                args.pr, {'tooling': self.main, 'head': self.head, 'base': pr['base']['sha']})
        self.policy = parse_policy(blob(self.repo, tree(self.repo, self.main)['policy/automation.toml']).decode())
        self.comments = client.comments(self.repository, args.pr)
        operator = Path('~/.config/sphereceti/operator.toml').expanduser()
        self.storage = args.storage or parse_operator(operator.read_text() if operator.is_file() else '').storage

    def records(self):
        """Official records on this PR, oldest first: authorized publisher, intact, complete, not advisory."""
        from sphereceti.review_records import collect_records
        found = collect_records(self.comments, {'repository': self.repository, 'pr': self.pr['number']}, self.policy)
        return [(c, r) for _, (c, r) in sorted(found.items()) if not r['advisory'] and r['completion'] == 'complete'
                and r['execution_mode'] in ('commit', 'manual')]


def script_revision():
    """The commit this script ran from, marked `+modified` when the script differs from it."""
    try:
        run = lambda *a: subprocess.run(['git', '-C', str(ROOT), *a], capture_output=True, text=True,
                                        check=True).stdout.strip()
        modified = run('status', '--porcelain', '--', 'scripts/carry_over_predict.py')
        return run('rev-parse', 'HEAD') + ('+modified' if modified else '')
    except (OSError, subprocess.CalledProcessError):
        return None


def run_predict(args):
    context = Context(args)
    records = context.records()
    if args.record is not None:
        records = [(c, r) for c, r in records if c['id'] == args.record]
    if not records:
        raise RecordError('no official record' + (f' {args.record}' if args.record else '') + ' on this PR')
    comment, record = records[-1]
    result = predict(context.repo, record, main=context.main, head=context.head, description=context.description)
    result['record_comment'] = comment['id']
    costs = run_costs(context.storage, context.repository, record)
    if costs:
        result['estimate'] = {k: costs[k] for k in ('source', 'run', 'head')}
        result['estimate']['saved'] = savings(result['carry'], costs['rubrics'])
        result['estimate']['per_rubric'] = costs['rubrics']
    result['recorded_at'] = datetime.now(timezone.utc).replace(microsecond=0).isoformat()
    result['script_revision'] = script_revision()
    result['id'] = entry_id(result)
    return result


def run_compare(args):
    context = Context(args)
    predictions = [e for e in read_log(args.log) if e.get('kind') == 'prediction' and e.get('pr') == args.pr
                   and e.get('repository') == context.repository]
    if args.prediction:
        predictions = [e for e in predictions if e.get('id') == args.prediction]
    if not predictions:
        raise RecordError(f'no logged prediction for PR #{args.pr} in {args.log}')
    prediction = predictions[-1]
    records = context.records()
    old = [(c, r) for c, r in records if c['id'] == prediction['record_comment']]
    newer = [(c, r) for c, r in records if c['id'] > prediction['record_comment']
             and (args.record is None or c['id'] == args.record)]
    if not old:
        raise RecordError(f"the predicted-from record {prediction['record_comment']} is no longer an official record")
    if not newer:
        raise RecordError('no newer official record to compare with yet')
    (old_comment, _), (new_comment, new_record) = old[0], newer[-1]
    costs = run_costs(context.storage, context.repository, new_record)
    per = costs['rubrics'] if costs else (prediction.get('estimate') or {}).get('per_rubric')
    result = compare(prediction, old_comment['body'], new_record, new_comment['body'], per)
    result['new_record']['comment'] = new_comment['id']
    result['saved']['cost_source'] = (f"local run {costs['run']} ({costs['source']})" if costs else
                                      'the prediction\'s estimate' if per else None)
    result['recorded_at'] = datetime.now(timezone.utc).replace(microsecond=0).isoformat()
    result['script_revision'] = script_revision()
    result['id'] = entry_id(result)
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    commands = parser.add_subparsers(dest='command', required=True)
    for name, text in (('predict', 'predict per rubric from the latest official record'),
                       ('compare', 'compare a logged prediction with the next official record')):
        p = commands.add_parser(name, help=text)
        p.add_argument('--pr', type=int, required=True)
        p.add_argument('--record', type=int, help='official record comment id (predict: the one predicted from; '
                                                  'compare: the new one); default the newest')
        p.add_argument('--json', action='store_true')
        p.add_argument('--append', action='store_true', help='append the result to --log (otherwise nothing is written)')
        p.add_argument('--log', type=Path, default=LOG, help='JSON lines log (default: the committed experiment log)')
        p.add_argument('--source-repo', type=Path, help='a local Git store to read objects from (only read)')
        p.add_argument('--cache-dir', type=Path, default=Path('~/.cache/sphereceti/carry-over-predict'),
                       help='source cache fetched from GitHub when --source-repo lacks a commit')
        p.add_argument('--storage', help='operator state directory for per-rubric costs (default: operator.toml)')
        if name == 'compare':
            p.add_argument('--prediction', help='logged prediction id (default: the newest for this PR)')
    args = parser.parse_args(argv)
    from sphereceti.local_review import ReviewError
    try:
        result = run_predict(args) if args.command == 'predict' else run_compare(args)
    except (RecordError, ReviewError, GateError, OSError, ValueError, KeyError, TypeError,
            subprocess.SubprocessError) as error:
        parser.exit(2, f'carry_over_predict {args.command}: {error}\n')
    if args.append:
        append(args.log, result)
    print(json.dumps(result, indent=2, ensure_ascii=False) if args.json else
          render(result) if args.command == 'predict' else render_comparison(result))
    return 0


if __name__ == '__main__':
    sys.exit(main())
