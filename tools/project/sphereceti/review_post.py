"""Credential-bearing publication phase; never imported into a provider process.

Adapts TauCetiReview@afb424eda89e8ac96d9eb69f6a88972055a4cd1b runner/post.py's
confirmed-publication discipline (Apache-2.0, TauCetiReview contributors). SphereCeti uses
append-only issue comments, exact-body readback, API identity, and no legacy scoreboard parser.
"""
from __future__ import annotations

import json
import re
import subprocess
import time

from .review_records import RecordError, identity, intact, parse_record


class HTTPError(RecordError):
    """A GitHub call answered with an HTTP error status (e.g. 405 or 409 for a merge)."""

    def __init__(self, message, status):
        super().__init__(message)
        self.status = status


class ReadFailure(RecordError):
    """One read attempt that failed: GitHub's status and response headers when a response arrived.

    `kind` is `http` (a response with `status`), `timeout`, `connection` (no response) or
    `invalid` (an unparseable response). Whether to retry is the caller's decision.
    """

    def __init__(self, message, *, status=None, headers=None, kind="http"):
        super().__init__(message)
        self.status, self.headers, self.kind = status, dict(headers or {}), kind


STATUS_LINE = re.compile(r"HTTP/[0-9.]+ ([0-9]{3})[^\n]*\n")
NEXT_STATUS = re.compile(r"(?m)^HTTP/[0-9.]+ [0-9]{3}")


def responses(text):
    """[(status, headers, body)] from `gh api --include` output: one block per page.

    A JSON body is parsed; any other body (e.g. a proxy's HTML error page) is None. Header names
    are lower-cased. Raises ValueError when the output is not a sequence of such blocks.
    """
    found, at, decoder = [], 0, json.JSONDecoder()
    while at < len(text):
        line = STATUS_LINE.match(text, at)
        if not line:
            raise ValueError("expected an HTTP status line")
        headers, at = {}, line.end()
        while at < len(text):  # header lines up to the first empty line
            stop = text.find("\n", at)
            row, at = (text[at:], len(text)) if stop == -1 else (text[at:stop], stop + 1)
            row = row.rstrip("\r")
            if not row:
                break
            name, colon, value = row.partition(":")
            if colon:
                headers[name.strip().lower()] = value.strip()
        nxt = NEXT_STATUS.search(text, at)
        try:
            body, stop = decoder.raw_decode(text, at)
        except ValueError:
            body, stop = None, nxt.start() if nxt else len(text)
        found.append((int(line.group(1)), headers, body))
        at = stop
        while at < len(text) and text[at] in " \r\n\t":
            at += 1
    return found


class GitHub:
    concurrent = True  # independent `gh api` subprocesses; the queue's reads may run in parallel
    # Set by merge_observation.Reader: one attempt per read, reporting GitHub's status and rate-limit
    # headers on failure (ReadFailure), so that the reader itself decides on retries and delays.
    read_headers = False

    def call(self, endpoint, *, payload=None, paginate=False, method=None):
        if method not in (None, "PATCH", "PUT") or (method and payload is None):
            raise RecordError("unsupported GitHub method")
        if self.read_headers and method is None and (payload is None or endpoint == "graphql"):
            return self.read_once(endpoint, payload, paginate)
        command = ["gh", "api", "--hostname", "github.com", endpoint]
        if paginate:
            command += ["--paginate", "--slurp"]
        if payload is not None:
            command += ["--method", method or "POST", "--input", "-"]
        from .worker_cli import BACKOFF, primary_reset, rate_limit_reason
        # Only a read (no payload) is ever retried, and only after a secondary rate limit.
        for pause in (*BACKOFF, None) if payload is None else (None,):
            try:
                result = subprocess.run(command, input=json.dumps(payload) if payload is not None else None,
                                        capture_output=True, text=True, timeout=60)
            except (OSError, subprocess.SubprocessError) as error:
                raise RecordError("GitHub operation failed; publication is unconfirmed") from error
            if not result.returncode:
                break
            reason = rate_limit_reason(result.stderr) if payload is None else None
            if reason == "primary":
                raise RecordError(f"GitHub API rate limit exhausted (resets {primary_reset()})")
            if reason != "secondary" or pause is None:
                status = re.search(r"\(HTTP (\d{3})\)", result.stderr or "")
                if status:
                    raise HTTPError("GitHub operation failed; publication is unconfirmed", int(status.group(1)))
                raise RecordError("GitHub operation failed; publication is unconfirmed")
            time.sleep(pause)
        try:
            value = json.loads(result.stdout)
        except ValueError as error:
            raise RecordError("GitHub returned invalid JSON") from error
        return value

    def read_once(self, endpoint, payload, paginate):
        """One `gh api --include` read (a GraphQL query is a read too): the parsed body, or for
        `paginate` the list of page bodies as `--slurp` gives it. A failure raises ReadFailure with
        the failing response's status and headers, so Retry-After and the rate-limit reset are known."""
        command = ["gh", "api", "--hostname", "github.com", endpoint, "--include"]
        if paginate:
            command.append("--paginate")
        if payload is not None:
            command += ["--method", "POST", "--input", "-"]
        try:
            result = subprocess.run(command, input=json.dumps(payload) if payload is not None else None,
                                    capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired as error:
            raise ReadFailure("no response within 60 seconds", kind="timeout") from error
        except (FileNotFoundError, PermissionError) as error:  # no usable gh: retrying cannot help
            raise ReadFailure(f"gh could not run ({type(error).__name__})", kind="connection") from error
        except (OSError, subprocess.SubprocessError) as error:
            raise ReadFailure(f"the request could not be made ({type(error).__name__})", kind="connection") from error
        try:
            blocks = responses(result.stdout)
        except ValueError:
            blocks = None
        stderr = (result.stderr or "").strip()
        detail = re.sub(r"^gh: |\s*\(HTTP [0-9]{3}\)$", "", stderr.splitlines()[0] if stderr else "")[:200]
        if result.returncode:
            if blocks:
                status, headers, _ = blocks[-1]
                raise ReadFailure(detail or f"HTTP {status}", status=status, headers=headers)
            raise ReadFailure(detail or "no response", kind="connection")
        if not blocks or any(status >= 300 or body is None for status, _, body in blocks) or (
                not paginate and len(blocks) != 1):
            raise ReadFailure("GitHub returned an unreadable response", kind="invalid",
                              status=blocks[-1][0] if blocks else None, headers=blocks[-1][1] if blocks else None)
        bodies = [body for _, _, body in blocks]
        return bodies if paginate else bodies[0]

    def comments(self, repository, pr):
        pages = self.call(f"repos/{repository}/issues/{pr}/comments?per_page=100", paginate=True)
        if not isinstance(pages, list) or not pages or any(not isinstance(p, list) for p in pages):
            raise RecordError("incomplete comments response")
        comments = [c for page in pages for c in page]
        if any(not isinstance(c, dict) or type(c.get("id")) is not int for c in comments):
            raise RecordError("invalid comment response")
        if len({c['id'] for c in comments}) != len(comments):
            raise RecordError("duplicate comment pages; refresh before deciding")
        return comments

    def approved_revision(self, repository, revision, current):
        if revision == current:
            return True
        value = self.call(f"repos/{repository}/compare/{revision}...{current}")
        return (value.get("status") in ("ahead", "identical")
                and value.get("merge_base_commit", {}).get("sha") == revision)


def publish(client, rendered, record, policy, revalidate):
    """POST only after final evidence refresh; adoption/readback never trusts body identity.

    A timeout can leave a comment on GitHub. Retrying adopts an exact unedited authorized
    record. Cosmetic duplicates are possible across independent machines; they convey the
    same content ID and cannot clear a contest or change supersession semantics.
    """
    if not policy.posting:
        raise RecordError("posting is disabled by approved repository policy")
    repository, pr = record["repository"], record["pr"]
    existing = client.comments(repository, pr)
    for comment in existing:
        if (comment.get("body") == rendered and identity(comment) in policy.authorized_reviewers
                and intact(comment, repository, pr)):
            revalidate()
            return {"state": "confirmed", "comment_id": comment["id"], "identity": identity(comment),
                    "authorized": True, "adopted": True, "merge_eligible": False}
    revalidate()  # Head/base/context/policy can advance during a provider run or comment scan.
    posted = client.call(f"repos/{repository}/issues/{pr}/comments", payload={"body": rendered})
    if not isinstance(posted, dict) or type(posted.get("id")) is not int:
        raise RecordError("GitHub did not confirm a comment ID")
    comment = client.call(f"repos/{repository}/issues/comments/{posted['id']}")
    if (not isinstance(comment, dict) or comment.get("id") != posted["id"]
            or comment.get("body") != rendered or not intact(comment, repository, pr)):
        raise RecordError("published comment readback did not match; no authenticated receipt")
    if parse_record(comment["body"])["record_id"] != record["record_id"]:
        raise RecordError("published record content changed")
    actor = identity(comment)
    return {"state": "confirmed", "comment_id": comment["id"], "identity": actor,
            "authorized": actor in policy.authorized_reviewers, "adopted": False, "merge_eligible": False}
