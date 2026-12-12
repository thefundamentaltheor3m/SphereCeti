# Trusted candidate builds (#6)

**Adapted from the TauCeti contributors' work**, particularly
[TauCeti's PR workflow](https://github.com/TauCetiProject/TauCeti/blob/b743b607ce3e9742b18026ad79082e5d15badff5/.github/workflows/pr-build.yml),
[configuration attestation](https://github.com/TauCetiProject/TauCeti/blob/b743b607ce3e9742b18026ad79082e5d15badff5/scripts/attest-pr-config.sh),
[attestation tests](https://github.com/TauCetiProject/TauCeti/blob/b743b607ce3e9742b18026ad79082e5d15badff5/scripts/test_attest_pr_config.py),
[sandbox build](https://github.com/TauCetiProject/TauCeti/blob/b743b607ce3e9742b18026ad79082e5d15badff5/scripts/sandbox-build.sh), and
[bubblewrap regression tests](https://github.com/TauCetiProject/TauCeti/blob/b743b607ce3e9742b18026ad79082e5d15badff5/scripts/test_bwrap_pin.py).
Every link names commit `b743b607ce3e9742b18026ad79082e5d15badff5`.
These sources are Apache-2.0; the [license](../../LICENSE) and attribution headers are retained.
The [source ledger](../../tools/upstream-lock.toml) records destinations and modifications.
The shell attestation and its tests are adapted source; the Python gate, launcher, and workflow
are SphereCeti-specific implementations of that design. Credit for the isolation design,
package/binary pin, and probe requirements belongs to TauCeti.

## Three inputs and two verdicts

The `Trusted candidate` workflow (`pr-build.yml`) handles PRs targeting `main`. It runs only as a
[dispatched refresh](#dispatched-refresh) on main, which the [trusted sweep](#trusted-sweep) starts
for each new PR head; it has no `pull_request_target` trigger
([why](#no-pull_request_target-trigger)). It has three distinct inputs:

- **T:** `github.workflow_sha`, the approved base workflow revision. Checkout, policy,
  configuration, sandbox launcher, checker, and build command all come from T.
- **H:** the full PR head SHA named by the refresh and confirmed against the PR at run start.
  The gate fetches that exact commit, reads every tree entry, and materializes raw Git blobs
  without checkout filters or `export-ignore`. Advancing a branch cannot change H during the run.
- **D:** T's unchanged `lake-manifest.json`, `lean-toolchain`, and both possible Lakefile
  spellings. Host preparation builds only T, verifies dependency checkout revisions and
  clean tracked sources, rechecks configuration, then moves dependencies into H's fresh `.lake`.
  Candidate root build artifacts and Lake configuration caches are never restored.

A separate job, with no checkout or candidate execution, posts `trusted-build` and
`trusted-scope` statuses to H. Only that job has `statuses: write`. The build job has
`contents: read`, no persisted checkout credential, and no status/merge token.
The two contexts are intentionally distinct from the existing unprivileged `build` check.
A successful build does not authorize automation or establish mathematical correctness.

The gate compares H against its exact merge base with the event's base SHA for scope, but
compares configuration against **T**, even if the merge base is older. In #6, any dependency
or Lakefile change prevents candidate execution and needs human review. A human can review
and land such a change through ordinary CI; there is no automatic bump exception.
Missing commits, invalid configuration, empty diffs, incomplete Git reads, and unsupported
source entries fail closed. Git trees supply the whole diff, so no GitHub files API page limit
or rename heuristic can hide a protected deletion.

## Scope and review

`SphereCeti/**/*.lean` is potentially mathematical, except the protected `Basic.lean`,
`Pinned.lean`, and `Suggested.lean` contracts. Root aggregators, roadmap targets and documents,
config, tooling, rubrics, workflows, and unknown paths are protected. `STATUS.md` and
`PROGRESS.md` are report paths and still require human review. Every changed path, including
both sides of a rename and mode changes, participates; mixed changes take the restrictive route.

A `mathematical` scope result additionally requires every path to match an allowlist from T's
policy. The shipped allowlist is `SphereCeti/`, the whole proof library. Its prefix semantics
admit any library module (`.lean` file) under that directory, whatever its topic. Topics are not
enumerated, because new topic directories appear constantly. A path outside the directory, such as
`SphereCetiRoadmap/…` or the root `SphereCeti.lean`, does not match. A PR that only adds or
modifies library modules therefore receives `mathematical` scope and a successful `trusted-scope`.
The following receive `human_review`:

- the gate's protected files `SphereCeti/Basic.lean`, `SphereCeti/Pinned.lean` and
  `SphereCeti/Suggested.lean`;
- any edit to the frozen library root `SphereCeti.lean`, including an import of the PR's own module;
- a non-Lean file under `SphereCeti/`;
- a change mixed with specification, roadmap, CI, policy, dependency, tooling or script paths.

Neither classification nor any policy switch triggers a merge or an approval by itself: a merge
also needs the controller's full decision, including an opted-in maintainer's formal approval of
the exact head ([merge controller](merge-controller.md)). Candidate policy cannot authorize itself.

Infrastructure PRs test proposed tooling in the existing unprivileged `pull_request` workflow.
That result lets humans review the change; it does not make the proposed tooling authoritative.
The trusted workflow deliberately does not run for stacked PRs targeting unapproved feature
branches. Once a stack is rebased/retargeted onto approved main, the trusted path applies.
The initial #6 PR can test its components in CI but cannot run itself as approved tooling.
Branch protection is unchanged; activating new required contexts is a separate human decision.
In particular, do not require `trusted-scope` for all human infrastructure PRs.

## Sandbox boundary

Host bootstrap uses TauCeti's exact Elan release archive and SHA-256 from
[`elan.json`](../../tools/ci/elan.json), then installs the approved `lean-toolchain` and
restores Mathlib's cache. It does not fetch an installer from a moving branch.
The launcher verifies the exact Ubuntu 24.04 bubblewrap package/binary pin recorded in
[`bubblewrap.json`](../../tools/ci/bubblewrap.json). The installer grants user namespaces to
that binary through its AppArmor profile. Namespace creation is mandatory, with no fallback
for user, network, PID, IPC, UTS, or cgroup isolation; nested user namespaces are disabled.
As in the pinned TauCeti implementation, candidate symlinks must not influence mount setup.
The complete immutable tree rejects symlinks, submodules, control-character paths, and tracked
`.git`, `.lake`, `.venv`, or `lake-packages` before any host candidate operation.

The launcher itself receives an empty environment. A synthetic read-only root exposes system
runtime files, the approved toolchain, T at `/gate`, and H at `/project`. Only H's newly created
`.lake` is a writable project mount; `/tmp` and `/dev` are private. Host home, runner command
files, host processes, and host network are absent. The build executes T's checker and build
script, never H's helper scripts. Candidate Lean remains arbitrary code inside this boundary.

Before execution, probes require a working sandbox and verify distinct namespaces, empty
PID-1 environment, denied host-network access, an invisible host canary, denied writes to the
root/tools/source/system mounts, a working `.lake` write, and blocked nested namespaces.
A failed or unavailable probe stops before any candidate build. Candidate stdout/stderr is
buffered and emitted with Actions command processing suspended; the resume token is generated
only after the process exits. The build has a 30-minute timeout and the job a 45-minute timeout.
Output/resource exhaustion fails the run rather than yielding a successful verdict.

This is the pinned TauCeti bubblewrap boundary, not a virtual machine or a claim to contain
kernel exploits. [#8](compiled-audits.md) extends this boundary with complete inventory builds,
compiled module/axiom checks, lint, and an exact roadmap admission ledger. Its limits for
compiled artifacts and hostile native code are documented there. The mathematical roadmap
and the Lean rc1/TauCeti/Mathlib pins are unchanged.

## Tested merge

The candidate is what would land: the exact PR head merged into the workflow's own main commit
(`github.workflow_sha`). The resolve step computes `git merge-tree --write-tree <main> <head>`. A
conflict stops the run before any candidate step. It then makes a local merge commit with parents
main and head; that commit is never pushed. The gate's scope is main to that merge commit, which is
the PR's change as applied to main. Configuration attestation and the sandbox build that commit.

The status job publishes a third status on the head, `trusted-merge`, from the same run:
`Tested merge tree <tree> with main <main>` (at most 108 characters). Its state follows the build;
without a computed merge it is `No tested merge with main <main>` and fails. Every description is
checked against GitHub's 140-character limit before anything is published.

## Dispatched refresh

The workflow runs on `workflow_dispatch`, on main only, with inputs `pr` and `head`; this is its
only trigger. The refresh was first added beside `pull_request_target`, so that a PR whose review
is still current could get a new trusted build when main moves. A sibling workflow was not used,
because it would need its own reviewed workflow ID before any of its statuses could qualify. It
would also duplicate the sandbox job and drift from it. Extending this file kept one approved
workflow ID, one status producer and one copy of the isolation steps. Now that
`pull_request_target` is gone, every trusted run is a refresh: the [trusted sweep](#trusted-sweep)
dispatches one for each new head, and the merge controller or a maintainer can dispatch one too.

- `run-name` is `refresh #<pr> at <head>`, so the runs API shows the binding (`display_title`).
- **Start.** The resolve step validates both inputs. It refuses any ref other than main, then
  reads the PR from the API. The PR must be open with base `main` in this repository, and its head
  must equal the requested `head`. Its `base.sha` is GitHub's snapshot and may lag main, so the
  merge with the dispatched main commit is built regardless. Otherwise nothing is fetched and the
  run fails with the reason.
- **Build.** The head is fetched by exact SHA from the PR's head repository, anonymously, and
  checked with `rev-parse`. Everything after that is what the former `pull_request_target` path
  ran: main's gate and tooling, configuration attestation (`attest-pr-config.sh` accepts
  `workflow_dispatch` as the same trusted-base mode), and the sandbox. No secret is exposed to
  candidate code. Both the resolve and the publish step refuse any event other than
  `workflow_dispatch`.
- **Publish.** The status job re-reads the PR and main before publishing; this is the race guard.
  If the PR is no longer open, or its head, its base or main changed since the start, it
  publishes nothing and says why. Otherwise it posts the statuses on the head commit.
  `trusted-build` attests
  `Approved tooling refresh: <result>; tooling <workflow_sha>; pr <N>; base <sha>`.
- **Superseded.** When the PR is still open into main and only main or the head moved during the
  run, the refresh is superseded: the status job ends successfully with a notice such as
  `refresh superseded: main moved from <old> to <new> during the run; nothing published; the
  trusted sweep will dispatch a new refresh`. This happens on busy days, and a failure would only
  send a "Run failed" notification. The sweep dispatches the new head, or the same head again on
  the new main (see [the sweep](#the-sweep)). A failed or cancelled candidate job still decides
  the run's conclusion. Every other refusal (a closed or retargeted PR, a changed `base.sha` alone,
  an unreadable answer) fails the run, as do the length guard and the start refusals.
- **No evidence without statuses.** Every reader of trusted evidence (`assess_checks`, through
  the merge controller's observation, auto-approval and the worker) starts from the statuses on
  the head and follows their run-attempt link; it reads a run's conclusion only for the attempt
  those statuses name. A superseded run publishes none, so its success is never evidence. The
  only other reader of a refresh run's conclusion is the sweep's coverage check.
- **Length.** An explicit 140-character guard runs before the race guard. An over-long description
  (for example a 9-digit PR number with a `cancelled` result) publishes nothing and fails, even if
  the run was also superseded.
- **Concurrency.** The group is per PR (`inputs.pr`), so a newer refresh of the same PR supersedes
  an in-progress one.
- **Permissions.** Workflow-level `pull-requests: read` lets both reads happen. `statuses: write`
  stays on the status job alone.

## Trusted sweep

### No `pull_request_target` trigger

Since 2026-12-02, GitHub blocks `pull_request_target` workflows on public repositories by
default, unless an Actions policy allows them. While `pr-build.yml` still declared that trigger,
every push to a PR ended in a "startup failure" run, with the annotation "GitHub restricts
`pull_request_target` on public repositories by default". Each one also sent the maintainer a
notification, `Run failed at startup: Trusted candidate - <branch> (<sha>)`. These runs never built
anything, so the trigger was removed. `pr-build.yml` runs only as a
[dispatched refresh](#dispatched-refresh), and `trusted-build`, `trusted-scope` and `trusted-merge`
come only from those refreshes. The evidence rules are unchanged: `assess_checks` and the merge
controller still accept trusted statuses from an earlier `pull_request_target` run attempt, bound
as before ([merge observation](merge-observation.md#trusted-check-provenance)).

`area-labels.yml` still declares `pull_request_target` and still ends in a startup failure on each
push; the sweep's `labels` job does its work. A repository Actions policy (Settings → Actions →
Policies) that allows `pull_request_target` for that one file would restore it; that needs a
repository admin, and does not bring back the trigger in `pr-build.yml`.

### The sweep

`trusted-sweep.yml` runs from main with the job token only: after every CI run (so within minutes
of a push), every 15 minutes as a fallback (GitHub throttles schedules on public repositories to a
few runs a day in practice), and on `workflow_dispatch`:

- **Refresh.** `scripts/trusted_sweep.py refresh` lists open, non-draft PRs against main and
  dispatches the [dispatched refresh](#dispatched-refresh) above for each head that has no
  `trusted-build` status. It skips a head that already has a refresh run for that exact head
  that is queued, running, failed or cancelled, so each head gets one automatic attempt. A refresh
  that succeeded covers its head only through the `trusted-build` status it published: a
  [superseded](#dispatched-refresh) one published nothing, so the head is dispatched again on the
  new main. It also skips a head with an earlier `pull_request_target` run (from before that
  trigger was removed) that is still going or succeeded. At most 10 dispatches per sweep; the
  rest wait for the next. Stacked PRs are skipped, as they never get trusted runs.
- **Labels.** The labeler from `area-labels.yml` runs on open PRs (stacked ones too) updated in the
  last 90 minutes, with `sync-labels: true`.
- **Trust.** Nothing here checks out or runs PR code. The refresh is the existing mechanism: it
  runs main's workflow and tooling, resolves the PR from the API and checks the head itself, so the
  dispatch inputs are only a request. A refresh started this way is accepted exactly as one a
  maintainer starts.
- **Latency.** A trusted build starts up to about 15 minutes after a push, later if GitHub delays
  the schedule. A failed or cancelled refresh is not retried automatically (a superseded one whose
  candidate job failed included); dispatch it by hand
  (`gh workflow run pr-build.yml --ref main -f pr=N -f head=SHA`).
- **Permanent.** The sweep is the only automatic source of trusted runs, so it stays even if an
  Actions policy later allows `pull_request_target` again.

## Validation and diagnosis

```bash
lake env python3 -m unittest discover -s tests -p 'test_*.py'
python3 -I scripts/validate_dependencies.py
```

Git-fixture tests cover immutable heads, protected/mixed diffs, candidate tool/policy edits,
config substitution, large diffs, renames, stale bases, raw materialization, and rejected tree
entries. Attestation tests retain and adapt TauCeti's regression cases. Launcher tests check
credential isolation arguments, approved command selection, output handling, and fail-closed
startup/probes/pin validation.

CI on Ubuntu 24.04 also installs the exact binary and runs
`python3 -I scripts/test_sandbox_smoke.py --toolchain "$(lean --print-prefix)"`.
This mandatory positive smoke performs the real probes and builds disposable Lean fixtures
using T's script despite a failing candidate helper and a host credential canary.
CI then runs `scripts/test_trusted_build_smoke.py`, which exercises the complete checkout
through raw materialization, configuration attestation, dependency staging, and the sandbox.
That CI-only script consumes the checkout's dependency cache after the ordinary build;
it tests proposed tools without posting authoritative statuses. Neither smoke silently skips
unsupported hosts. Locally, a pin mismatch or unavailable network/user namespace is a failed sandbox
prerequisite; do not bypass it to run candidate code on the host.

`trusted_gate.py` and `run_sandbox.py` are internal entrypoints requiring explicitly selected
inputs. Passing a local directory or a SHA to them does not establish that it is approved;
the workflow establishes T. This build layer does not invoke providers or publish reviews.
