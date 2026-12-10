# SPDX-License-Identifier: Apache-2.0
"""A PR's transitive import closure, read from Lean `import` lines; Lean is never run.

Moved from the read-only carry-over experiment, PR #293 (branch review/carry-over-experiment at
927a7dc6129dba5f47ddc2c6410ac8479d73157b, scripts/carry_over_predict.py: HeaderError,
header_imports, module_path and import_closure), so the merge controller's relaxed carry-over rule
(carry_over.library_test) does not import from scripts/. The behaviour is unchanged except that
blobs are read through a callable, so the same closure is computed from local Git objects, from
Git's merge of a head into main, or from GET-only API reads.

Any header this reader cannot parse exactly, a local import that names no file, or an unreadable
file is a problem, and a closure with a problem is unknown: the caller then re-reviews everything.
"""
from __future__ import annotations

import re


class HeaderError(ValueError):
    """A Lean header this reader cannot parse exactly; the closure is then unknown."""


# Lean's module header (Lean/Parser/Module/Syntax.lean in the pinned toolchain): an optional
# `module`, an optional `prelude`, then one `[public] [meta] import [all] Name` per import. Spaces
# and `--` or nested `/- -/` comments separate tokens; a doc comment (`/--`, `/-!`) is a command and
# ends the header, as does any other token.
PART = r"(?:«[^»\n]*»|[^\W\d][\w'!?]*)"
NAME = re.compile(PART + r"(?:\." + PART + r")*")
SPACE = re.compile(r"\s+")
# A capitalized module name, so prose such as "import of" in a later docstring is not mistaken for one.
LATE_IMPORT = re.compile(r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?[A-Z«][^\n]*", re.M)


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


def module_path(name):
    """`SphereCeti.E8.Lattice` -> `SphereCeti/E8/Lattice.lean` (guillemets removed)."""
    return '/'.join(part.strip('«»') for part in re.findall(PART, name)) + '.lean'


def import_closure(entries, seeds, read):
    """Local Lean files reachable from `seeds` through header imports in the tree `entries`
    (path -> (mode, oid)); `read(oid)` returns a blob's bytes.

    Returns {'files': {path: oid}, 'external': [module], 'problems': [reason]}. A module is local when
    its first component is the top-level name of a Lean file or directory in the tree (SphereCeti,
    SphereCetiRoadmap, ...); a local import that names no file, an unreadable file or an unparseable
    header is a problem, and any problem makes the closure unknown. Other modules (Mathlib, TauCeti,
    Lean's own) are external: their content is fixed by the dependency pins, which are review inputs.
    A seed absent from the tree (a file the PR deletes) has no imports.
    """
    roots = {path.split('/', 1)[0].removesuffix('.lean') for path in entries if path.endswith('.lean')}
    files, external, problems, cache = {}, set(), [], {}
    queue = sorted(set(seeds), reverse=True)
    while queue:
        path = queue.pop()
        if path in files or path not in entries:
            continue
        oid = entries[path][1]
        files[path] = oid
        try:
            if oid not in cache:
                cache[oid] = read(oid)
            names = header_imports(cache[oid].decode('utf-8'))
        except (HeaderError, UnicodeDecodeError, ValueError, OSError) as error:
            # GateError and RecordError (an unreadable blob) are ValueErrors.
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
