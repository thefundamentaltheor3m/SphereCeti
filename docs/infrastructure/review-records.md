# Review records, authentication, and explicit posting

**Adapted from the [TauCetiReview contributors](https://github.com/TauCetiProject/TauCetiReview)
at [afb424e](https://github.com/TauCetiProject/TauCetiReview/tree/afb424eda89e8ac96d9eb69f6a88972055a4cd1b),
Apache-2.0:** [`runner/post.py`](https://github.com/TauCetiProject/TauCetiReview/blob/afb424eda89e8ac96d9eb69f6a88972055a4cd1b/runner/post.py)
supplies the separate publication phase and confirmed-write discipline;
[`runner/merge_from_scoreboard.py`](https://github.com/TauCetiProject/TauCetiReview/blob/afb424eda89e8ac96d9eb69f6a88972055a4cd1b/runner/merge_from_scoreboard.py)
supplies the scoreboard/supersession design. SphereCeti adds exact evidence binding,
API identity checks, strict parsing, and its own contest/replacement rules. The original
import and upstream tests remain unchanged in [#9](https://github.com/thefundamentaltheor3m/SphereCeti/pull/9).
The adapter extends [#10](https://github.com/thefundamentaltheor3m/SphereCeti/pull/10).

## Commands and activation boundary

```bash
# Local review: creates result.json, advisory.md, record.json, and record.md.
sphereceti review 9 --provider codex --budget-usd 5 --no-post

# Inspect current records through GitHub without invoking a provider or posting.
sphereceti review 9 --read-records --json

# Review and publish (the default); --post fails instead of degrading if policy forbids it.
sphereceti review 9 --provider codex --budget-usd 5 --post
```

A live review posts by default and `--no-post` keeps it local; see
[posting by default](local-review.md#posting-by-default). `--post` is incompatible with dry runs
and locally supplied source references. The approved
remote-main policy must enable `posting`; a candidate policy or operator preference cannot
enable it. The shipped policy still has `posting = false` and no authorized reviewers.
No publishing occurs during tests or installation. No code in this PR merges anything,
creates Apps, grants permissions, or changes branch protection.

The CLI runs providers in the existing isolated engine subprocess. Publishing and record
inspection run in the parent, with GitHub credentials absent from the engine/provider
environment. The GitHub client fixes the hostname to `github.com`, requires complete paginated
comment responses, and treats API errors as errors. It never falls back to an empty queue.
Provider-specific isolation limits remain those documented for the [local adapter](local-review.md).

## What a record attests

`review_records.py` renders one strict versioned envelope at the start of a comment. It carries
repository/PR, head, integration base, diff base, dependency digest, full tooling revision,
installed tooling digest, effective engine/rubric/policy digests, review-context and PR-description digests,
completion, execution mode, ten verdicts, and per-rubric contest watermarks. The content ID
binds those fields and the exact rendered summaries/findings. Duplicate fields/markers, unknown
schemas, bad types, and altered rendered bodies are rejected; there is no legacy-table fallback.

The visible body follows the pinned scoreboard's layout (`runner/render.py`): an advisory
warning when the record cannot qualify, one overall line, then a table with the scoreboard's
icons (✅ approve, 🟡 changes, ⛔ block, ⚠️ error, ▫️ not run), a rubric link to the pinned upstream
rubric, the verdict, and the first sentence of the reasoning. Each reviewed rubric then has a
collapsed `<details>` section with the full reasoning and each finding's location, issue, fix and
evidence as a list. Provider code and file:line references render as literal inline or fenced
code, never HTML entities. Prose is escaped so it cannot open HTML, links, mentions, or blocks.
No provider text can form `<!--`, so it cannot inject another machine marker.

**Schema 2: scoped re-review records.** `sphereceti review N --rubrics reuse` produces the one
official partial record: `schema_version: 2` adds `rubrics: ["reuse"]`, its scope, with
`completion: partial`. Every rubric outside the scope is `absent` with watermark 0, and the
headline says only that rubric was re-run on this head. It is non-advisory only when every rubric
of its scope ran again in that very run on that head (the engine's manual mode), under the same
conditions as a complete record. Any other subset, and any unfinished run, stays an advisory
schema-1 partial record, as before. Complete records stay schema 1, so a schema-1 reader reads them
unchanged. A schema-1 reader refuses a schema-2 record as an unsupported schema, which only blocks.
Scoped records count only under the experimental relaxed carry-over rule (policy switch
`relaxed_carry_over`, [controller](merge-controller.md)); with the switch off they are skipped like
any partial record.

Rendering is deterministic but presentation only. `body_sha256` covers the published text,
and readers hash that stored text rather than re-rendering it. Records published by an earlier
renderer therefore remain valid under the same schema; tests keep the #36 and #53 records.
A comment, including its envelope, stays within 60,000 UTF-8 bytes (GitHub allows 65,536
characters). An oversized record shortens provider fields deterministically and then omits
the details. A visible note points to the publisher's local `result.json` for the full text.

A local file is only an attestation proposal. A content hash provides integrity, not identity
or proof that inference ran. A trusted publisher is responsible for the attestation it posts.
Readers obtain the comment's immutable user ID, App ID, type, location, and timestamps from
GitHub's API; body text and display names cannot supply these facts.

Approved `authorized_reviewers` entries use `user:12345` or `app:12345`. An App entry requires
both an API-reported Bot author and matching `performed_via_github_app.id`. A user-to-server
App token represents its user, not the designated bot. These identities follow GitHub's
[issue-comment API](https://docs.github.com/en/rest/issues/comments) and
[App user authentication model](https://docs.github.com/en/apps/creating-github-apps/authenticating-with-a-github-app/authenticating-with-a-github-app-on-behalf-of-a-user).
Authorization is always checked against the current approved policy; removing an identity
revokes its records' authority. App installation/token setup remains an operator action.

Only a complete normal/manual review with matching installed tooling, approved context,
all required documents, and unchanged candidate configuration can propose a non-advisory
record. Partial, errored, shadow, reply-only, prospective, and missing-context results remain
advisory. Publication by an unauthorized identity also cannot qualify, even if the body
claims completeness. Every local result and publication receipt retains `merge_eligible: false`.

## Freshness and publication

Immediately before POST, the parent refreshes remote references and materializes exact source
objects again. It compares all effective evidence, base/head, and policy bindings, checks that
posting is still permitted, and verifies that the reviewed tooling is an ancestor of approved
main. A changed policy, integration base, head, or evidence stops publication. A final reference
read follows materialization. The GitHub API has no atomic head-conditioned issue-comment POST;
a subsequent race can leave a stale comment, but a reader's current-state check rejects it.

An unrelated main-branch mathematics commit does not change the effective policy/tooling
content digest. An older recorded tooling revision remains usable only when GitHub confirms
it is an ancestor of current approved main and all effective bindings still match. Changed
conventions, README/specification, PR description, source locks, dependencies, tools, or audit policy invalidate
the affected record. Provider choice is not a repository policy change.

The poster creates a new issue comment and reads it back. Only an exact body, confirmed ID,
correct repository/PR, and unedited API timestamps produce a receipt. It never edits another
reviewer's comment, publishes the old TauCeti scoreboard marker, or runs a model during
publication. Before a write, an exact unedited authorized record can be adopted after an
ambiguous earlier POST. Independent machines can still produce cosmetic duplicates; the
same content ID does not reset contests or change the decision. Local artifacts survive a
publication failure, and [`review-publish`](local-review.md#publishing-a-saved-run) can publish that saved
record later without running inference again. The [archive adapter](review-archive.md) queues metadata before posting and synchronizes its
immutable outbox separately; archive failure does not undo a review comment.

## Replacement reviews and contests

A newer complete non-advisory record supersedes the same publisher's earlier decision at the
same head. A different publisher cannot erase that publisher's blocker. Advisory/partial
records cannot supersede authorized decisions. With the relaxed carry-over switch on, a scoped
record newer than its publisher's latest complete record on the head overrides that record's
verdicts and watermarks on its scope only. It must approve, or it blocks, and a newer complete
record supersedes it. A scoped record alone is not a review: at least one complete record is
required. An edited or malformed authorized record is
a barrier to reusing older approval; append a fresh complete record to replace it. Publication
never PATCHes records. GitHub administrators can delete comments; this reader
relies on the live API inventory. The separate archive retains local execution facts, not
authenticated publication receipts.

A PR author or currently authorized reviewer can contest a known record by posting an issue
comment beginning with this marker and then the contest text:

```text
<!--sphereceti-contest:v1 {"comment":12345,"record":"FULL_RECORD_CONTENT_ID","rubric":"correctness"}-->
Please reconsider the finding because ...
```

The comment ID identifies the specific publisher's record, even if another publisher attests
to identical content. The parent obtains author identity and comments from GitHub; outsider, edited, unknown-record,
and other-head contests do not qualify. A valid contest prevents that publisher's review
from being safe until a subsequent complete record demonstrates that the relevant rubric
adjudicated its comment ID. A new same-head record alone does not clear the contest.

For `--post`, the adapter supplies API-identified contests to the existing engine's author-reply
path and uses manual mode when contests exist. The engine's `last_reply_seen` watermarks enter
the record. Local `--reply-file`/`--replies-json` inputs remain available for advisory work but
cannot be supplied alongside `--post`. Subset or budget-truncated runs remain advisory even
when they adjudicate one contest. Human replies contain untrusted prose, not policy.

### Contesting a finding in an ordinary comment

To dispute a finding, the PR author writes a line that starts with the directive in any ordinary
PR comment, followed by the reasoning:

```text
/sphereceti contest generality
I believe this finding cannot be implemented: `IsZLattice ℝ Λ` needs ...
```

- **Syntax:** `/sphereceti contest <rubric>` at the start of a line. `<rubric>` is one of the ten
  rubric ids, case-insensitively. The reasoning is the rest of that line plus the following lines,
  up to the next `/sphereceti` line or the end of the comment. One comment can contest several
  rubrics. Lines in fenced code blocks and quoted lines are ignored. `@sphereceti contest` is
  accepted too. The `/` form is the documented one: no GitHub account `sphereceti` existed when
  this was written (read-only `gh api users/sphereceti` returned 404). If someone registered that
  name, `@sphereceti` would notify them, and `/` never notifies anyone.
- **Who can contest:** the PR author, a currently authorized reviewer, or a repository owner or
  collaborator. GitHub's API reports these as the comment's author ID and `author_association`.
  Directives from anyone else are ignored, so an outsider can neither block acceptance nor place
  text in a reviewer's prompt.
- **Binding:** a contest attaches to the latest record posted before the comment, by any
  publisher (authorized or advisory) and on any head, whose verdict on that rubric is
  `request_changes` or `block`. A directive with no such record is not a contest.
- **Next review:** the next posting review fetches the comments before inference. It passes each
  unanswered contest, with the contested finding taken from that record's body, to that rubric
  only, even when the head has moved. Both texts are untrusted. They arrive JSON-quoted inside a
  per-run delimiter, with an instruction to judge the current code and ignore instructions in
  them. A pass carries at most 6,000 characters per reply, 4,000 characters of the finding, and
  the newest 3 contests per rubric. A longer or older contest is not passed. The record then
  says "Author reply not considered", and the contest stays unanswered.
- **Output:** the reviewer must answer each contest in its verdict JSON with
  `contest_responses` (`comment`, `stands`, `reason`). The record's rubric details then show
  "Author reply considered: <link>" and whether the finding still stands on this head, and why.
  The verdict itself is about the code reviewed now.
- **Edits:** the review uses each comment's text as fetched before inference. An edit after that
  stops publication (`an author contest was edited during the review; rerun`), in
  `review --post` and in `review-publish`.

**Reading rules.** A contest blocks only the publisher whose record it contests. That publisher's
current record is not accepted until one of its records answers the contest. Answering requires
all of the following:

- the answering record was published after the contest comment's last edit (`created_at` not
  earlier than the comment's `updated_at`);
- its comment ID is higher than the contest's;
- its `contests_through` watermark for that rubric is at least the contest's comment ID.

The watermark rises only for a contest the reviewer explicitly answered. Merely passing the
reply, an errored or budget-stopped rubric, or a missing or malformed answer leaves the contest
unanswered. A later record that considered the reply counts as answering it, even if a still
later record of the same publisher has a lower watermark. An answer does not depend on which way
it went: "still stands" with a reason is an answer. A record by another publisher never answers
someone else's contest. Editing a contest after it was answered reopens it. The unanswered
contest appears in `--read-records` reasons as `user:N: unanswered contest on <rubric> (<link>)`.
PR selection also treats a PR with an unanswered contest as needing review, on any head. The
structured `sphereceti-contest:v1` marker above keeps its same-head rules.

## Review evidence is one input

`--read-records` returns `review_safe` and concrete denial reasons. It checks approved current
context, full records, API authorization, staleness, supersession, and contests. When no record is
accepted for the current head, `carry_over` lists each older reviewed head with whether its records
carry over through "Update branch" merges and exactly why or why not
([rule](merge-controller.md#per-pr-actions-stale-build-versus-stale-review)). The text output prints
one `Older review <H1>: ...` line per head. It always
returns `merge_eligible: false`: trusted build/scope producer checks, the compiled audits from
[#8](https://github.com/thefundamentaltheor3m/SphereCeti/pull/8), branch protection, and path
eligibility are inputs to the later shared merge-decision PR. A green record does not claim
that the mechanical checks passed. Infrastructure/specification changes still require humans.

See [tracking issue #23](https://github.com/thefundamentaltheor3m/SphereCeti/issues/23) for review order, prerequisites and landing status. All infrastructure lands before roadmap #1.

## Validation

Pure regression tests cover the rendered layout, code and HTML escaping, deterministic size
truncation, earlier published records, schema/body forgery, API user/App identity, every stale binding,
policy revocation, unapproved tooling, advisory modes, edited records, per-publisher replacement,
and authenticated contests. Fake-GitHub/fake-provider CLI tests exercise explicit publication,
read-only inspection, policy denial before inference, and head advancement before POST. Both
fresh wheel and source installations exercise the same paths outside the checkout. No tests
invoke paid inference or publish real GitHub comments.
