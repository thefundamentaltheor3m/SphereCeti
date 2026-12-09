# Stack check

The stack check keeps one comment on each open PR whose Git history appears to carry another open
PR's commits. The comment names the PRs and commits involved and suggests a next step. The check
never closes a PR, never blocks a merge, and never calls a PR a violation: the rule and its
reasons are in [Stacked PRs](../../CONTRIBUTING.md#stacked-prs).

The idea comes from Tau Ceti's
[no-stacking policy](https://github.com/TauCetiProject/TauCetiTools/blob/70275ec56d5b1cead0acd03c785bb145353e2fc6/tauceti_tools/assets/scripts/stack-policy.md)
(TauCetiTools 70275ec), which finds confirmed stacks from Git history alone, then comments, closes
and blocks merge. SphereCeti's check is advisory and staged, and is an independent implementation
(`scripts/stack_check.py`) that copies no code.

## What it reports

| Finding | What happens |
|---|---|
| A PR against `main` carries commits of other open PRs | A comment names them, their commits and the files they account for in the diff, and suggests targeting the parent's branch or waiting for the parents to land and then merging `main`. |
| A stacked PR carries, beyond its base branch, commits of other open PRs | The same comment, relative to the base branch. |
| A stacked PR's base is a branch no open PR heads (such as `stack/*-base`) that combines two or more open PRs | A comment says that stacking on several open parents is discouraged for new work, and that this stack drains as its parents land. |
| A stacked PR targets one open PR's branch, or a base holding a single open PR | No comment, however many ancestors the parent has. The `stacked` label is added if missing. |

When a finding goes away, the comment is edited into a one-line "resolved" note, and edited back if
the finding returns. Extra copies of the comment are deleted. Each comment is written by
`github-actions[bot]` and carries the marker `<!-- sphereceti-stack-check:v1 -->`; markers in
anyone else's comments are ignored.

## How it decides

- **Git only.** The check fetches this repository's branches and `refs/pull/*/head` into a
  temporary bare store with `--filter=blob:none`, so commits and trees only, never file contents.
  It never checks out or runs PR code and never reads titles or descriptions. Main's history is
  excluded throughout.
- **Who owns a commit.** Each commit beyond `main` belongs to the open or closed PR, or the non-main
  base branch, whose head is nearest to it: one that contains it while no other head containing it
  lies below. Ties go to a PR before a base branch, then to the older PR; this is where shared
  ancestry cannot show which PR depends on which, and the comments say "appears to". Commits of a
  closed PR or of a base branch (such as a `stack/*-base` merge) are never attributed to an open PR.
- **What counts.** For a PR against `main`, every commit beyond `main`; for a stacked PR, only
  the commits beyond its base branch.
- **Landed content.** A parent's commits stop counting once their change is on `main` in content,
  even though they stay in the child's history (a squash merge leaves them there). That is when
  the child has `main`'s version of every file those commits change, so its diff no longer
  contains their change, or when some recent first-parent `main` commit has the parent's version of
  all those files. A merge commit counts only for the files where it differs from all its parents.
- **Hints.** Same author and same fork are shown next to a parent as hints. They never decide
  anything.

## Running it

`.github/workflows/stack-check.yml` runs from the default branch with the job token only, on the
same triggers as `trusted-sweep.yml` (after each CI run, hourly, and on `workflow_dispatch`),
because GitHub blocks `pull_request_target` on this public repository. The job has
`contents: read` and `pull-requests: write`; actions are pinned to commits.

Each run reads the open PRs and their marker comments with one or two GraphQL queries (at most 20
read calls) and makes at most 30 writes; the rest wait for the next run. A PR whose pull ref has
not yet caught up with its head is left alone until the next run.

A dry run prints the findings and planned writes and writes nothing:

```bash
GITHUB_TOKEN=$(gh auth token) python3 -I scripts/stack_check.py --repo thefundamentaltheor3m/SphereCeti --bodies
```

Tests: `python3 -m unittest tests.test_stack_check`.

## Limits

- Content copied without its commits (rebased, cherry-picked or squashed into another branch) is
  not linked to its PR.
- The landed-content test compares files by path, so a file the child renamed or deleted can look
  landed.
- When two branches share commits but neither head contains the other, the older PR is taken as
  the parent; the comment says so.
- A parent's change that landed more than 20 `main` commits (touching its files) ago, and that the
  child has not picked up by merging `main`, can still be reported.
