# Progress reporting adapter

The preceding stack layers supply the Progress sources and documentation evidence. This
adapter bundles and consumes those resources from the same checkout.

**Credit: [TauCetiProgress contributors](https://github.com/TauCetiProject/TauCetiProgress),
Apache-2.0, at [880e8b9](https://github.com/TauCetiProject/TauCetiProgress/tree/880e8b9737973bfbd8f1f214f4ac2ded67f5b856).**
The adapter executes the original [file renderers/validators](https://github.com/TauCetiProject/TauCetiProgress/blob/880e8b9737973bfbd8f1f214f4ac2ded67f5b856/progress/files.py)
and [first-parent window algorithms](https://github.com/TauCetiProject/TauCetiProgress/blob/880e8b9737973bfbd8f1f214f4ac2ded67f5b856/progress/window.py),
and carries forward the [plan/cadence](https://github.com/TauCetiProject/TauCetiProgress/blob/880e8b9737973bfbd8f1f214f4ac2ded67f5b856/progress/plan.py)
and [prose-context](https://github.com/TauCetiProject/TauCetiProgress/blob/880e8b9737973bfbd8f1f214f4ac2ded67f5b856/progress/context.py)
design. Original prompts, license, source and all 11 regression scripts remain unchanged in #12's
bundle. Its operational launchers and transports remain inactive.

The root wheel bundles `tools/progress` from the same checkout. Source distributions include
that tree too, so rebuilding a wheel never fetches a second SphereCeti revision. The upstream
commit and import manifest remain pinned; draft evidence binds the manifest digest instead
of a historical SphereCeti packaging commit. Regenerate older local drafts before validation.
Review the source import and documentation evidence before the adapter and its packaging
integration. Both prerequisites are ordinary ancestors in the serialized stack.

At runtime, `progress_sources.py` verifies the fixed manifest digest and all 32 resource hashes,
then loads only `files.py` and `window.py` in private module namespaces. The window algorithms
receive a restricted read-only Git process transport with timeouts, no inherited credentials,
no replacement objects/lazy network fetching, and external helpers disabled. No global `progress`
package is installed. The provenance ledger records the same-tree resource integration.

## Local workflow

Install the project with its bundled sources with `uv sync --locked`. Use a local source checkout
with the documented commits available and a generated `docs/` tree from #13 as fixture input.
The source checkout's `HEAD` is the report baseline. Drafts are written to a new directory outside
that checkout; the commands never update its roadmap, reports, branches, or GitHub state.

```sh
uv run --locked sphereceti progress plan --repo /path/to/checkout \
  --evidence-dir /path/to/publication/docs --from <full-initial-cursor> --json

uv run --locked sphereceti progress prompt --repo /path/to/checkout \
  --evidence-dir /path/to/publication/docs --from <full-initial-cursor>

uv run --locked sphereceti progress prepare --repo /path/to/checkout \
  --evidence-dir /path/to/publication/docs --from <full-initial-cursor> \
  --prose /tmp/report-prose.json --output /tmp/report-draft --json

uv run --locked sphereceti progress validate --repo /path/to/checkout \
  --evidence-dir /path/to/publication/docs --draft /tmp/report-draft --json
```

`report-prose.json` has exactly `status` and `progress` text fields plus `citations`, a list of at
most five declaration names from the plan's context. The prompt gives the prose bounds and
project-specific instructions before the original TauCeti reference prompts. Supply prose yourself
or through a separately chosen writing tool; this adapter invokes no model or provider. The
renderer owns framing, cursors, PR numbers, classifications and links. Prose cannot supply HTML,
reserved markers or arbitrary links. Validation checks format and evidence bindings, not the truth
of free prose; a human still reviews it.

The output contains `plan.json`, `prose.json`, `prompt.txt`, and exactly two proposed changes under
`changes/`: replaceable `STATUS.md` and append-only `PROGRESS.md`. It is a reviewable local artifact,
not publication. Validation regenerates the expected bytes and rereads current source/evidence;
a changed plan, stale cursor, altered context, changed report baseline, or extra path is refused.
To check an actual candidate Git commit, add `--candidate <full-candidate-sha>` to `validate`.
That commit must descend from the plan baseline, change exactly the two root report files, and
match the validated bytes. README/roadmap edits, symlinks, executable reports and unrelated paths
are rejected. No command commits or copies the draft into the checkout.

## Evidence and window contract

The adapter understands #13's declaration-reference schema, not a guessed Lean source parser:

- Read `SOURCE_SHA` before and after the declaration index, audit and module pages. Require exact
  cursor bytes and a consistent snapshot. Reject redirects, oversize responses, malformed/duplicate
  JSON, unexpected repositories, changed dependency pins and missing declaration anchors.
- Bind the index to the compiled audit digest. Require complete declaration coverage, module
  ownership, exact axiom sets, matching counts and the expected target/library classification.
- End the window at the actually documented revision, even when local `HEAD` is newer. Require
  it to be in local history. An ahead, missing or rewritten cursor fails instead of skipping work.
- Initialize the first window only with an explicit full `--from` revision. Subsequent windows use
  the last `PROGRESS.md` cursor; a contradictory override is refused. Require status/progress
  agreement, contiguous windows and no repeated PRs.
- Use TauCetiProgress's first-parent PR selection. PR numbers come from accepted commit subjects;
  they are reporting attribution, not API authentication of pull requests. Local fixtures carry
  no publication authority.
- Include compiled declarations in changed modules as context. The schema lacks declaration
  positions, so the adapter does not claim that every such declaration was introduced in the
  window. No approximate declaration parser or line-attribution guess is substituted.
- Measure the minimum reporting interval from the last commit that touched `PROGRESS.md`, not
  its display timestamp or a local model run. `no_changes` and `not_due` do not advance a cursor.

The current repository is a roadmap package. All plans have `production_evidence: false`, an empty
`achievements` list, and an explicit missing-production-evidence entry. Roadmap declarations remain
targets even without admissions; admission-dependent library glue retains its label. Draft framing
states that these are not proved production milestones. #13's current scaffold has zero owned
declarations; this is represented honestly rather than filled with invented achievements.

## Published reads and activation

`policy/reporting.toml` is accepted project policy, packaged with the adapter. Its `docs_url` is
empty by default; a normal `progress plan` reports missing published evidence and exits with status
1 without querying Git. `--evidence-dir` enables an explicitly untrusted fixture preview, never a
substitute for published evidence. Operator preferences and cwd files cannot override the accepted
endpoint or source identity.

After #13 is actually deployed, a reviewed policy change can set its plain HTTPS documentation
base URL. The reader fetches it anonymously and follows its actual cursor, not the latest Git
branch or deployment time. Production milestones still require a separately approved production
documentation adapter; a self-asserted `production_evidence: true` is rejected by this schema.

`publication_allowed` remains false even with a configured read endpoint. The existing automation
reporting switch remains off. There is no reporting push/post command, notification workflow,
provider invocation, or automatic cadence scheduler in this PR. Code installation, evidence
publication, human-reviewed report changes and automation activation remain distinct steps.

## Validation and review tracks

```sh
uv run --locked python -B -m unittest discover -s tests -p 'test_progress_adapter.py' -v
uv run --locked python -I scripts/run_progress_tests.py
uv lock --check
uv build
python3 scripts/test_package.py
```

The upstream harness runs all 11 unchanged scripts (232 checks) offline in disposable Git fixtures.
Adapter regressions cover published-revision lag, malformed evidence, classification/link forgery,
local drafts, cadence, byte-exact appends, stale state and real candidate-path scope. Fresh wheel and
source installs exercise the CLI from a foreign cwd with conflicting local configuration.

All infrastructure lands before roadmap #1. The live landing map belongs in the
infrastructure tracking issue, not in this guide.

## Dashboard issue

Separately from the periodic prose reports, the pinned issue
[#279](https://github.com/thefundamentaltheor3m/SphereCeti/issues/279) is a live status board.
`.github/workflows/progress-dashboard.yml` regenerates its body with
`scripts/progress_dashboard.py publish 279` after every push to main, hourly, and on demand.
Run `python3 scripts/progress_dashboard.py render` locally (with `gh` signed in) to print it.

It reuses the CLI's own logic (`sphereceti.board`), so it agrees with `sphereceti reviews`:
- the survey and readiness: CI review-ready, not a draft, not conflicting;
- the stack gate: waiting on a parent PR, or on a `stack/*-base` branch no PR heads;
- the official review-record reader: authorized publishers, the PR's author excluded, carry-over
  through update-branch merges.

Everything is about each PR's current head, never about the account that runs it.

The issue opens with what matters most and moves to the details:

1. **A headline,** two lines:
   - the admitted targets and how they divide, e.g. "242 admitted roadmap targets · 108 named in
     merged PRs (45%) · 43 named only in open PRs · 91 with no linked PR found" (the three add up
     to the total);
   - the merges, and the main commit the counts come from: "57 content PRs merged, 5 this week ·
     counts from main at abc1234".

   It has no queue mechanics.
2. **E8 optimality**, the first section: the planned proof route to the E8 sphere-packing
   theorem. Layer 11's `spherePackingConstant_eight` is `rw [E8.isOptimal, E8.packing_density]`,
   and the route has four milestones: the E8 packing density, the unrestricted Cohn–Elkies bound,
   the auxiliary function and its Fourier transform, and its signs and normalization.
   - **Mapping:** `E8_MILESTONES` in `scripts/progress_dashboard.py` lists each milestone's
     `Suggested.lean` targets, by the names Progress by layer uses, with a one-line rationale. A
     milestone includes the shared infrastructure it needs; Leech-only targets, and those that only
     periodic uniqueness, the root count or stability use, are left out. Each target counts toward
     one milestone only.
     - The tests check that every name is declared in `Suggested.lean`, so a renamed target fails
       them instead of silently leaving its milestone.
     - A target connected to its proof leaves the counts and is listed apart.
   - **Table:** one row per milestone, with the columns of Progress by layer, the same 20-cell bar,
     and a status:
     - "named in merged PRs" when all its targets are;
     - otherwise, when some targets are named only in open PRs, "in open PRs: #a, #b": those PRs,
       then any author action "Who can move what?" lists for them ("#87: address generality");
     - otherwise "missing:" and the first three targets with no linked PR;
     - "no admitted targets left" once all of them are connected.
   - **E8 optimality route:** a bold last row over all four milestones, with its counts phrased as
     "N targets named in merged PRs · M only in open PRs · K with no linked PR".
   - **Under the table:**
     - a line saying the targets are coverage of the planned proof route: whether the theorem
       itself is complete is a separate question, answered by checking its transitive dependencies
       for admissions, not by these counts;
     - a note for each pinned input a milestone still uses. `E8.packing_density` invokes
       `Pinned.E8Packing_density`, whose body is `sorry`: "Production density formula pinned;
       local bridge still admitted". It is outside the counts, and the note goes once the
       declaration no longer invokes `SphereCeti.Pinned`.
   - **Per-milestone lists:** collapsed, with the rationale, grouped as in the per-layer lists.
     - A note can qualify a target: for example, only one direction of each `_zero_iff` target is
       needed.
     - "Not counted here" lists what a milestone mentions without counting: a pinned input, a
       possible route (`E8.integralLatticeIsometry`, MIGRATION H1), or a target counted under
       another milestone (`CohnElkies.bound_eq_lattice_density_of_isSharp`, under milestone 2).
   - **Caveat:** the same as in Progress by layer: named is not proved.
3. **Progress by layer.** Each layer's admitted targets are the declarations
   whose body contains `sorry` in that layer's section of `SphereCetiRoadmap/Suggested.lean`, with
   comments stripped and namespaces tracked. An earlier rough count gave 239, so compare with counts
   made this way. This is name matching only. Each target gets one label, the first that applies:
   - **named in merged PRs:** a merged content PR's description names it;
   - **named only in open PRs:** only open content PRs' descriptions name it;
   - **no linked PR found:** neither does.

   - **Table:** one row per layer, a bold **Total** row, and the columns Layer, Progress, Named in
     merged PRs, Named only in open PRs, No linked PR and Targets.
     - Progress is a 20-cell bar, the same width in every row: █ merged, ▒ open only, ░ none.
     - A layer with no admitted targets shows `—` and, instead of a bar, a note on why:
       - layer 0: toolchain and dependency checks tracked in `MIGRATION.md`;
       - layer 5: theta identities supplied by pinned TauCeti and specialized through SphereCeti's
         lattice bridge;
       - layer 11: final formulas assembled, each depending on optimality and the packing's density
         in its dimension.
   - **Contributor pointer:** under the table, a line points to `sphereceti intend <declaration>`
     (and `--register`, see #43) for claiming a target with no linked PR.
   - **Per-layer lists:** one collapsed list per layer that has targets, grouped as "No linked PR
     found" first (where contributors can start), then "Named only in open PRs", then "Named in
     merged PRs", each with the PRs that name it. A target named in both counts once, under merged.
   - **Name matching:** word boundaries on namespace-qualified names (`IntegralPresentation.
     carrierEquiv`, `E8.rootCard`) and `SphereCeti.Suggested.`-qualified ones. A bare short name
     counts only if it is unique among the targets and at least 8 characters. A form two targets
     share is never used.
   - **Caveat:** a name in a description means the PR was about that target, not necessarily that
     it settled it.
4. **Who can move what?** This view is account-independent: it answers "who can help?". `sphereceti
   reviews` answers "what should I review?". Three lists come first:
   - **Ready for an eligible reviewer:** revised, author replied, or never reviewed. The trusted
     checks have passed on the *current* head, and it is not a draft, not conflicting, and not
     held by a parent. Right after a push, before the trusted run posts, a PR is under Waiting for CI.
   - **Waiting for CI:** for example the trusted build not posted yet, or pending. Each moves up
     once the trusted checks pass on its current head.
   - **Author action that unblocks others:** a PR whose author can act, by addressing its
     current-head review (linked), resolving conflicts or fixing CI, and that others wait on.
     - Most unblocked first.
     - Each child it unblocks is listed under it, transitively and through base branches, with
       anything else that child waits on ("also waiting on #8", "also: failing CI"). Nothing
       promises a child is ready when the parent lands. After six children, the rest are
       counted ("+N more").
     - A base branch is a branch no PR heads. A PR a base branch was built from counts as its
       parent if any commit of the PR's own line of work is among the base's commits beyond main,
       or if the children's titles name it. If the PR was revised since, the line says the base
       needs refreshing.
   - **Stacks needing a refresh or retarget:** for maintainers, base branches with no open parent.
5. **Pipeline:** one summary line, then the open PRs per layer by state:
   - **ready to merge:** only when the merge controller's own read-only preview
     (`merge-control --pr N --json`) says it would merge;
   - **10/10 on current head:** otherwise, with the controller's state and its reason verbatim
     (clipped at about 240 characters), or "controller not consulted" and why;
   - changes requested; blocked (a partial review that stopped on a block counts); author replied;
     revised; awaiting first review; partial review; waiting for CI; failing CI; waiting on a
     parent; conflicting; draft.
6. **Merged in the last 7 days**, then the raw admission counts in a collapsed table, and the
   notes. The raw counts are the `sorry` count in each layer's section. They fall only when a
   target is connected, so a layer can read 0 while its theorems still depend on unfinished
   results.

The workflow checks out only main's own script, `tools/` and resources: the `sphereceti` package
has no runtime dependencies. It reads the roadmap, the policy and pull requests through the API,
and edits that one issue. It never affects review, CI or merging.
