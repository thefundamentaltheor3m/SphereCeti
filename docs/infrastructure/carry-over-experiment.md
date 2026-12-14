# Per-rubric review carry-over: a read-only experiment

**The official rule is unchanged until the data supports a change.** This experiment only predicts
and reports. It does not change what counts as an official 10/10, what the merge controller accepts,
or any existing output. A fresh trusted build and audit of the exact merge result stay required
whatever it predicts; it does not touch them.

`scripts/carry_over_predict.py` predicts, for each rubric of a PR's latest official review record,
whether that rubric's verdict could carry forward to current main (`carry`) or would need a fresh
run (`rerun`). It logs the prediction before the re-review that today's rule requires, then compares
it with the new official record. The script lives under `scripts/`, and the log under
`docs/infrastructure/`, neither of which is a review input. Landing them, or adding log lines later,
therefore forces no re-review under today's rule.

## Motivation

Today's rule ([option 2 and the update-branch carry-over](merge-controller.md)) re-reviews all ten
rubrics when *any* library file changed on main since the review. Imports are not traced. For
example, #243 (the E8 lattice) had a 10/10 at `be6b6ad`. The controller now reports `needs_review`
with `library changed on main since the review: SphereCeti/Contour/Segment/Continuity.lean`, because
#136 landed (`2a631c3`). Neither `SphereCeti/E8/Lattice.lean` nor anything it imports reads that
module.

With N ready PRs, each landing changes the library and invalidates every other ready PR's review.
Landing all N one at a time costs (N-1) + (N-2) + ... + 1 = N(N-1)/2 full re-reviews on top of the
N original reviews, or 10 rubric runs each:

| Ready PRs N | Re-reviews N(N-1)/2 | Rubric runs | Closure-only runs that could carry |
|---|---|---|---|
| 3 | 3 | 30 | 15 |
| 5 | 10 | 100 | 50 |
| 10 | 45 | 450 | 225 |

Rubrics run one at a time, so each landing also waits for the next PR's full re-review. One
measured run gives the scale: #243's newest complete local review (head `bbaf813`, Codex) took
$0.83 and 220 s of rubric time for ten rubrics. The five closure-only rubrics below took $0.39 and
93 s of that, about 48% of the cost and 43% of the time. At those rates the 45 re-reviews for N = 10
would save about $18 and 70 minutes of sequential review time. That is an upper bound.
Wider-library rubrics still rerun after every library landing. Closure-only rubrics carry only when
the landing touched nothing in the PR's import closure.

## What is compared

The record's `base`, `diff_base` and `tooling_revision` are compared with current main. The record's
head is compared with the PR's current head. Every input below that cannot be computed predicts a
rerun of every rubric.

| Input | How it is compared | When every rubric reruns |
|---|---|---|
| The PR's own diff | Same head: the change from the record's diff base equals the change against `merge-base(main, head)`. New head: `carry_over.py`'s conditions 1 (only update-branch merges of main follow the reviewed head) and 2 (the same change, path by path), called unchanged. | It differs, a non-merge commit follows the reviewed head, the reviewed head is gone, or main changed a file the PR also changes |
| Rubric text | The effective rubrics digest at current main (`tools/review/rubrics/` with `tools/review/project/` overlays replacing namesakes), recomputed from Git objects exactly as `review_resources.stage_engine` computes the record's `effective_rubrics_digest`. It is also checked against the digest the classification below was read from. | Either digest differs |
| Review tooling | Any `tools/` path changed on main since the review (`review tooling` in `carry_over.input_category`) | Any change |
| PR description | `sha256(title + "\n\n" + body)` against the record's `description_digest` | It differs |
| Other review inputs | Paths changed on main since the review, classified by `carry_over.input_category`: specification, policy, dependencies (`lake-manifest.json`, `lakefile.toml`, `lean-toolchain`), other | Any change. `tests/`, `docs/infrastructure/`, `scripts/` and `.github/` are not inputs, as today. |
| Library files on main | Library paths (`SphereCeti/`, `SphereCeti.lean`) changed on main since the review, split by the import closure | Inside the closure: everything reruns. Outside: only wider-library rubrics rerun. |
| Import closure | See below | It changed or cannot be computed |

**The import closure** is the set of modules the PR's changed Lean files import, transitively. It
is computed from the Lean `import` lines at two revisions: the reviewed head, and the tree that
lands (current main with the PR's own change applied). Lean is not built or run.

- The header reader follows the pinned toolchain's grammar (`Lean/Parser/Module/Syntax.lean`). That
  is an optional `module`, an optional `prelude`, then `[public] [meta] import [all] Name`. Spaces
  and `--` or nested `/- -/` comments may separate tokens. A doc comment or any other token ends the
  header.
- A module is local when its first component names a top-level Lean file or directory in the tree
  (`SphereCeti`, `SphereCetiRoadmap`). Other modules are external: Mathlib, TauCeti and Lean's own.
  Their content is fixed by the dependency pins, which are compared as inputs above.
- The closure changed when any local file in it has a different blob at the two revisions, or the
  set of external modules differs.
- Every rubric reruns on an unparseable header (an unterminated comment, a partial name `Foo.`, an
  import without a name), a local import naming no file, or an unreadable or non-UTF-8 file.

## Classification

Each rubric's prompt was read in its effective form: `tools/review/rubrics/<rubric>.md`, replaced
by `tools/review/project/<rubric>.md` where one exists (`reuse`, `scope`, `attribution`), after the
project's `_common.md`. The classification belongs to that text, effective rubrics digest
`37cfd5b578a0caa02c6064b319ddca85084ad322f5049ae1b53e3f042956d0de`. When the rubrics change, every
rubric is predicted to rerun until `CLASSES`, `CLASSIFIED_RUBRICS_DIGEST` and this table are
re-read and updated together.

- **Wider-library:** reruns whenever any library file outside the PR's import closure changed on
  main.
- **Closure-only:** carries when the PR's own diff, the rubric and the import closure are all
  unchanged.

Every reviewer can read and grep the whole candidate tree, so a class records what the prompt
directs the reviewer to judge, not what it could read. The comparison log measures whether a
closure-only rubric still finds something new.

| Rubric | Class | Why, from the prompt |
|---|---|---|
| `correctness` | closure-only | "Your job is semantic faithfulness: green proofs can still state the wrong theorem." It checks "quantifiers, the direction of implications, the objects, and edge cases" of the PR's statements against the definitions they use, which lie in the closure. "Whether material is worth having is the scope agent's job." Residual risk to watch: an unexercised predicate needs "a consuming theorem nor a nontrivial witness … in this PR or already on `main`". Nothing on main can consume a predicate the PR adds. A consumer of one the PR changes imports the PR, so it lies downstream, outside this closure. |
| `reuse` | wider-library | The project overlay requires searching "the candidate library `code/SphereCeti/`" for each new declaration. It also requires grepping "the SphereCeti library and TauCeti for its distinctive identifiers or proof shape, to find near-clones". A duplicate can land anywhere in the library. |
| `scope` | wider-library | The project overlay says "Skim what has recently merged citing the same target", and treats as in scope a priori "material that … already exists on `main`". Both depend on what landed elsewhere. |
| `attribution` | closure-only | The project overlay says "Check the diff against its stated sources". The sources are external: Sphere-Packing-Lean, TauCeti, Mathlib and papers, which `approved/PROVENANCE.md` and `approved/CONTRIBUTING.md` set (specification inputs, which rerun everything). Nothing asks it to read unrelated library files. |
| `api-design` | wider-library | General infrastructure "belongs in its canonical home, public, not `private` here". The canonical home may be a library file the PR does not import. The maintainers note that a new public API elsewhere may be the one the PR should match. |
| `generality` | wider-library | It flags assumptions "contradicted by a nearby more general theorem". A more general theorem can land in a module the PR does not import. |
| `placement` | wider-library | "Each declaration belongs in its canonical home: the file whose topic, level, and dependencies fit it". "New files join an existing topic subdirectory when one fits". The shared-prefix rule (`Foo.lean` beside `FooBar.lean`) depends on sibling files. |
| `naming` | closure-only | "A theorem name describes its conclusion", and it compares "name strength to statement strength", both properties of the PR's own statements. Mathlib names come from the pinned conventions document. "Check adjacent declarations first" is read as the declarations beside the new ones, in the PR's files and the APIs they extend, which lie in the closure. Residual risk to watch: namespace-mates in modules the PR does not import. |
| `documentation` | closure-only | "Docstrings describe the object or result, not the proof", and "a docstring must not promise more than the statement delivers". Both are judged against the PR's own statements. Residual risk to watch: a docstring reference to a module the PR does not import going "stale". |
| `proof-quality` | closure-only | "You judge how proofs are written, not whether they are correct". "Reliance on accidental definitional equality across wrappers or coercions" depends on definitions in the closure. Whether a factored lemma already exists elsewhere is reuse's question. |

The maintainers' starting point agrees: reuse and placement are certainly wider, api-design
probably. The shared `_common.md` sends every rubric to the pinned `dependencies/` and to "the
actual definitions". It sends no rubric other than reuse to the wider library.

## Running it

```bash
python3 scripts/carry_over_predict.py predict --pr 243            # print; writes nothing
python3 scripts/carry_over_predict.py predict --pr 243 --json --append
python3 scripts/carry_over_predict.py compare --pr 243 --append  # after the new official record
```

GitHub is read with GET requests only, through the merge observation's GET-only reader. The record
is the newest official one: an authorized publisher under current main's policy, intact, complete,
not advisory, commit or manual mode. `--record` picks another. Git objects come from
`--source-repo` when it holds them, else from a source cache (`--cache-dir`). That cache fetches
current main and `refs/pull/N/head`, as `sphereceti merge-observe` does.

The prediction gives, per rubric, its class, `carry` or `rerun`, and the specific reasons: the
changed file or input that triggered it. It also gives the overall prediction, and what today's rule
requires (everything or nothing) with the controller's own reasons. Where the operator's state
directory has per-rubric costs it adds an estimate of what carrying would save. Those costs come
from the local run whose `record.json` is this record (`record`), or else from the newest complete
local run of the same PR (`estimate`). The log names only the run's id, never a local path.

## Comparison protocol

1. **Before** a required full re-review of a PR that has an official record, run
   `predict --pr N --append`. Typical triggers are the controller reporting `needs_review` or
   `sphereceti reviews` listing the PR as revised.
2. Re-review every rubric exactly as today's rule requires, and publish the official record as usual.
   The prediction changes nothing about this run.
3. After the new official record is published, run `compare --pr N --append` from the machine that
   ran it, so its per-rubric costs are found.
4. Commit the new log lines in a PR that touches only `docs/infrastructure/carry-over-experiment/`.

`compare` reports per rubric:

| Outcome | Meaning |
|---|---|
| `confirmed` | Predicted `carry`; same verdict, no new finding |
| `missed` | Predicted `carry`; the verdict changed or a new finding appeared (a missed finding) |
| `rerun_changed` | Predicted `rerun`; the verdict or findings changed, so the rerun was needed |
| `rerun_unchanged` | Predicted `rerun`; nothing changed, so the rerun was conservative |
| `unknown` | The record omitted its details to fit GitHub's size limit, so findings cannot be compared |

A finding is new when its normalized `Issue` text does not appear in the older record's findings
for that rubric. A reworded finding therefore counts as new, which errs toward reporting misses.
`comparable` is false, with notes, when the new record reviews another head or ran at another main
than the prediction assumed.

The comparison also reports what would have been saved: the rubrics predicted `carry`, times their
cost and time. These come from the new record's local run, else from the prediction's estimate, else
they are unknown. A proposal to change the official rule should cite the log: how many comparable
predictions there were, every `missed` rubric with its finding, and the runs, cost and time saved.

## The log

`docs/infrastructure/carry-over-experiment/log.jsonl` holds one JSON object per line, sorted keys,
appended and never rewritten. A shared, committed log keeps the evidence reviewable. The CLI's
state directory is per operator. Each entry has:

- `schema` (`sphereceti.carry-over-experiment/v1`), `kind` (`prediction` or `comparison`), `id`,
  `recorded_at` and `script_revision`;
- for a prediction: `pr`, `record_comment`, the `record` and `current` revisions, `own_change`,
  `rubrics_digest`, `main_changes`, `closure`, `rubrics`, `rerun`, `carry`, `everything_reruns`,
  `today` and `estimate`;
- for a comparison: the `prediction` id, `new_record`, `comparable`, `notes`, `rubrics` (outcome
  per rubric), `missed` and `saved`.

## First data points

- **#243** (logged before its required re-review): from the record at `be6b6ad` (main `677d85c`) to
  head `c105720`, an update-branch merge of main `2a631c3`. The PR's change is the same, the
  rubrics and description are unchanged, and the only library change on main,
  `SphereCeti/Contour/Segment/Continuity.lean`, lies outside the closure of `SphereCeti/E8/Lattice.lean`
  (4 local modules). Prediction: rerun reuse, scope, api-design, generality and placement; carry
  correctness, attribution, naming, documentation and proof-quality. Today's rule: rerun
  everything.

  **Compared** with the re-review at `c105720` (record
  [7597130692](https://github.com/thefundamentaltheor3m/SphereCeti/pull/243#issuecomment-7597130692)):
  four of the five carried verdicts were confirmed, and all five reruns came back unchanged. The
  fifth carried verdict, documentation, was **missed**: it turned from approve to request changes on
  the `lattice_discrete` docstring (`SphereCeti/E8/Lattice.lean:343`). That line was already
  present and approved at `be6b6ad`. Its content and the library change are unrelated, so this miss
  is reviewer variance on unchanged input rather than an effect of the library change. A carried
  verdict would also have carried the earlier review's oversight. Carrying would have saved
  5 rubric runs, about $0.39 and 93 s.
- **#188** (logged before its re-review at `3e0cb23`): its last official record is on `bc4dd41`, and
  the PR has since gained fix commits. Predicted rerun everything, because the PR's own diff changed
  (`58603a3` is not an update-branch merge). This matches today's rule.
