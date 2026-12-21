"""A host-owned revision graph with serialized, compare-and-swap writes."""
from collections import deque
from copy import deepcopy
from dataclasses import asdict
import json
from secrets import token_hex
from threading import Lock

from core import research
from core.math import Diagnostic, fields, identity
from core.wire import FRAME
from core.feedback import compare_checks, diagnostics, interrupted, ticket, trust_manifest
from core.journal import Journal
from core.program.implementation import interpreter
from core.synthesis.inspection import compare, goals, inspect_sites, signatures

SCHEMA = "orproof.agent.v1"
MAX_BYTES, MAX_DEPTH, MAX_NODES = FRAME.size, FRAME.depth, FRAME.nodes
DIAGNOSTICS = 64
# Paths can contain arbitrary user keys, including keys in malformed JSON.
# Keep structural locations only. Never use a submitted name as a log label.
_LOCATION_FIELDS = frozenset("""
    schema op cursor revision task base head patch edits node expression body procedures
    params result requires ensures decreases name reads writes command state report request
    index case limits mode ticket goal digest checks submissions revisions rules controls
    reason status type value args arguments statements observation condition domains
    selector contract reference analysis data program input output actions problem
    arguments policy permissions proposal plan weights right left method splits attempts
    kind parent operation checkpoint writable budget
""".split())


def _location(path):
    if path in ("", "/"):
        return path
    if not path.startswith("/"):
        return None
    for field in path[1:].split("/"):
        if field in _LOCATION_FIELDS:
            continue
        if not (field.isascii() and field.isdigit() and len(field) <= len(str(MAX_NODES))
                and int(field) <= MAX_NODES and str(int(field)) == field):
            return None
    return path


def _summary(value):
    # Only type tags from the public vocabulary can be copied verbatim.
    if type(value) is str and value in ("Bool", "Nat", "Int", "Rat"):
        return value
    return {str:"string", bool:"boolean", int:"integer", list:"array", dict:"object",
            type(None):"null"}.get(type(value), "redacted")


def public_diagnostic(exc):
    """Only expose protocol fields, never request values, exception text or host paths."""
    return dict(code=exc.code, path=_location(exc.path),
                expected=_summary(exc.expected), actual=_summary(exc.actual))


REQUESTS = {
    **research.REQUESTS,
    "research_report": (("ref",), ()),
    "inspect": ((), ("revision", "node")),
    "history": ((), ()),
    "apply": (("cursor", "patch"), ()),
    "undo": (("cursor", "task", "base"), ()),
    "compare": (("base", "revision"), ()),
    "explain": (("revision", "goal"), ("index",)),
    "check": (("revision",), ("mode", "limits")),
    "report": (("index",), ()),
    "replay": (("revision", "index", "case", "digest"), ()),
    "resume": (("cursor", "ticket"), ("limits",)),
}


def _decode(line):
    return FRAME.parse(FRAME.text(line, "/"), "/")


class Workspace:
    """Only the host supplies the template, access policy, evaluation and rule versions."""
    def __init__(self, space, *, writable=None, revisions=128, submissions=512, evaluation=None, rules=(),
                 review=None, checks=64, state=None, analysis=None):
        self._space = deepcopy(space)
        self._task = self._space.task
        self._writable = frozenset(self._space.slots if writable is None else writable)
        if not self._writable <= self._space.slots.keys():
            raise Diagnostic("E_SITE", "/writable", list(space.slots), sorted(self._writable))
        for key, limit in (("revisions", revisions), ("submissions", submissions), ("checks", checks)):
            if type(limit) is not int or limit < 1:
                raise Diagnostic("E_BUDGET", "/"+key, "positive integer", limit)
        self._review = review.fresh() if review else None
        self._checks = []
        self._replays = []
        self._analysis = deepcopy(analysis)
        self._research = []
        self._manifest = dict(task=self._task.describe(), space=space.id, writable=sorted(self._writable),
                              checks=checks, review=self._review.manifest() if self._review else None,
                              interpreter=interpreter()["id"], evaluation=deepcopy(evaluation),
                              rules=deepcopy(list(rules)), revisions=revisions, submissions=submissions,
                              max_bytes=MAX_BYTES, max_depth=MAX_DEPTH, max_nodes=MAX_NODES,
                              diagnostics=DIAGNOSTICS,
                              observations=[asdict(o) for o in self._task.computation.observations])
        if analysis is not None:
            self._manifest["analysis_adapter"] = self._analysis.manifest()
        self._id = identity("agent-workspace.v1", self._manifest)
        # A process restart must not revive a command queued for a previous writer.
        # Session identity never participates in a mathematical or program identity.
        self._session = token_hex(16)
        initial = self._space.seed
        self._head = initial.id
        self._versions = {initial.id: initial}
        self._moves = []
        self._submitted = 0
        self._rejected = 0
        self._failures = deque(maxlen=DIAGNOSTICS)
        self._lock = Lock()
        self._journal = None
        if state is not None:
            store = Journal(state, self._manifest)
            # No authority flows from a saved verdict. Recompile all edits and rerun
            # every recorded check before allowing another writer in this session.
            for command, head in store.read(2*submissions + checks, MAX_BYTES):
                if type(command) is not dict or command.get("op") not in (
                        "apply", "undo", "check", "resume", "replay", *research.REQUESTS):
                    raise Diagnostic("E_JOURNAL", "/command", "known state transition", head)
                if command["op"] in ("apply", "undo", "resume"):
                    command["cursor"] = self._cursor
                self._dispatch(_decode(json.dumps(command, ensure_ascii=False,
                                                  separators=(",", ":")).encode("utf8")), restoring=True)
                if self._head != head:
                    raise Diagnostic("E_EVIDENCE", "/state/head", self._head, head)
            self._journal = store

    @property
    def _cursor(self):
        return identity("agent-cursor.v1", [self._id, self._session, self._head, len(self._moves)])

    def _revision(self, key):
        if type(key) is not str or key not in self._versions:
            raise Diagnostic("E_REVISION", "/revision", "known revision", key)
        return self._versions[key]

    def _move(self, op, target):
        self._versions.setdefault(target.id, target)
        self._moves.append(dict(op=op, base=self._head, revision=target.id))
        if op == "apply":
            self._submitted += 1
        self._head = target.id

    def _write(self, op, data):
        current = self._versions[self._head]
        if data["cursor"] != self._cursor:
            raise Diagnostic("E_STALE", "/cursor", self._cursor, data["cursor"])
        if op == "undo":
            if data["task"] != self._task.id:
                raise Diagnostic("E_SCOPE", "/task", self._task.id, data["task"])
            if data["base"] != self._head:
                raise Diagnostic("E_STALE", "/base", self._head, data["base"])
            if current.parent is None:
                raise Diagnostic("E_ROOT", "/base", "revision with a parent", current.id)
            target = self._versions[current.parent]
        else:
            if self._submitted >= self._manifest["submissions"]:
                raise Diagnostic("E_BUDGET", "/submissions", self._manifest["submissions"], self._submitted+1)
            target = self._space.apply(current, data["patch"], writable=self._writable)
            if target.id not in self._versions and len(self._versions) >= self._manifest["revisions"]:
                raise Diagnostic("E_BUDGET", "/revisions", self._manifest["revisions"], len(self._versions)+1)
        result = dict(revision=target.record(), changes=compare(self._space, current, target),
                      goals=goals(self._space, target), validation="typed", program_theorem="open")
        if self._journal:
            self._journal.append(data, target.id, result)
        self._move(op, target)
        return result

    def _require_check(self):
        if not self._review:
            raise Diagnostic("E_CHECK", "/check", "configured host review", None)
        spent = self._spent()
        if spent >= self._manifest["checks"]:
            raise Diagnostic("E_BUDGET", "/checks", self._manifest["checks"], spent+1)

    def _spent(self):
        return len(self._checks) + len(self._replays) + len(self._research)

    def _investigate(self, data, revision, prior=None):
        self._require_check()
        row = research.evaluate(self._analysis, self._id, self._space, self._writable,
                                revision, data, self._research, prior)
        if self._journal:
            self._journal.append(data, self._head, row)
        self._research.append(row)
        return row

    def _check(self, data, revision, prior=None):
        self._require_check()
        # If another process advanced the journal while Lean ran, its evidence
        # and regression state must not leak into this writer's next request.
        reviewer = deepcopy(self._review)
        request = data if prior is None else dict(data, mode=prior["mode"])
        result = reviewer.check(self._task, revision, self._manifest["rules"], request)
        result["index"] = len(self._checks)
        deps = self._dependencies(revision)
        result["trust"] = trust_manifest(result, self._task, deps, self._manifest["interpreter"])
        result["diagnostics"] = diagnostics(self._space, revision, result, self._writable, deps)
        result["resumed_from"] = prior["index"] if prior else None
        result["ticket"] = ticket(self._id, result) if interrupted(result) else None
        if self._journal:
            self._journal.append(data, self._head, result)
        self._checks.append(result)
        self._review = reviewer
        return result

    def _report(self, index, revision=None):
        if type(index) is not int or not 0 <= index < len(self._checks):
            raise Diagnostic("E_INDEX", "/index", "existing check index", index)
        report = self._checks[index]
        if revision and report["revision"] != revision.id:
            raise Diagnostic("E_SCOPE", "/revision", report["revision"], revision.id)
        return report

    def _resume(self, data, restoring):
        if data["cursor"] != self._cursor:
            raise Diagnostic("E_STALE", "/cursor", self._cursor, data["cursor"])
        saved = data["ticket"]
        if type(saved) is dict and saved.get("schema") == research.RESUME:
            if saved.get("workspace") != self._id or saved.get("revision") != self._head:
                raise Diagnostic("E_SCOPE", "/ticket", "same workspace and head", "mismatch")
            prior = research.continuation(self._research, saved, restoring)
            return self._investigate(data, self._versions[self._head], prior)
        if type(saved) is not dict or saved.get("workspace") != self._id or saved.get("task") != self._task.id:
            raise Diagnostic("E_SCOPE", "/ticket", "same host and task", "mismatch")
        revision = self._versions[self._head]
        prior = self._report(saved.get("index"), revision)
        if prior is not self._checks[-1]:
            raise Diagnostic("E_STALE", "/ticket/index", len(self._checks)-1, prior["index"])
        # Recovery rechecks the requested work even if a former timeout no
        # longer occurs. Never import the old pending list or outcome.
        expected = ticket(self._id, prior) if restoring else prior["ticket"]
        if expected is None or identity("ticket", expected) != identity("ticket", saved):
            raise Diagnostic("E_EVIDENCE", "/ticket", "host-issued continuation", "mismatch")
        return self._check(data, revision, prior)

    def _dispatch(self, data, *, restoring=False):
        if type(data) is not dict or data.get("schema") != SCHEMA:
            raise Diagnostic("E_SCHEMA", "/schema", SCHEMA, data.get("schema") if type(data) is dict else None)
        op = data.get("op")
        if type(op) is not str or op not in REQUESTS:
            raise Diagnostic("E_OPERATION", "/op", list(REQUESTS), op)
        required, optional = REQUESTS[op]
        fields(data, "", ("schema", "op", *required, *(k for k in optional if k in data)))
        if op in ("apply", "undo"):
            return self._write(op, data)
        if op == "resume":
            return self._resume(data, restoring)
        if op == "history":
            return dict(revisions=[x.record() for x in self._versions.values()], moves=self._moves,
                        replays=self._replays, research=[research.summary(r) for r in self._research],
                        checks=[{k: row[k] for k in ("index", "revision", "mode", "status", "resources",
                                                      "resumed_from", "ticket", "pending")}
                                for row in self._checks],
                        rejected=self._rejected, failures=list(self._failures))
        if op == "report":
            return self._report(data["index"])
        if op == "research_report":
            return research.lookup(self._research, data["ref"])
        rev = self._revision(data.get("revision", self._head))
        if op in research.REQUESTS:
            return self._investigate(data, rev)
        if op == "check":
            return self._check(data, rev)
        if op == "replay":
            prior = self._report(data["index"], rev)
            self._require_check()
            result = self._review.replay(self._task, rev, prior, data["case"], data["digest"])
            if self._journal:
                self._journal.append(data, self._head, result)
            self._replays.append(dict(request=data, result=result))
            return result
        if op == "compare":
            delta = compare(self._space, self._revision(data["base"]), rev)
            return dict(delta, checks=compare_checks(self._checks, data["base"], rev.id))
        if op == "explain":
            if "index" in data:
                report = self._report(data["index"], rev)
                issues = [row for row in report["diagnostics"] if row["goal"] == data["goal"]]
                if not issues:
                    raise Diagnostic("E_GOAL", "/goal", "diagnostic in this report", data["goal"])
                return dict(diagnostics=issues, check=report["index"], pending=report["pending"])
            for failure in reversed(self._failures):
                if failure["revision"] == rev.id and failure["goal"] == data["goal"]:
                    return dict(diagnostic=failure)
            for check in reversed(self._checks):
                if check["revision"] != rev.id:
                    continue
                issues = [row for row in check["diagnostics"] if row["goal"] == data["goal"]]
                if issues:
                    return dict(diagnostics=issues, check=check["index"], pending=check["pending"])
                proof = check["proof"]
                for goal in proof["goals"]:
                    if goal["id"] == data["goal"]:
                        return dict(goal=goal, check=check["index"], dependencies=proof["dependencies"],
                                    diagnostic=goal["name"] in proof.get("failed", []),
                                    pending=check["pending"])
            for row in goals(self._space, rev):
                if row["id"] == data["goal"]:
                    return dict(goal=row, dependencies=self._dependencies(rev),
                                editable=sorted(self._writable.intersection(row.get("sites", ()))))
            raise Diagnostic("E_GOAL", "/goal", "goal of this revision", data["goal"])
        sites = inspect_sites(self._space, rev, self._writable, data.get("node"))
        return dict(manifest=self._manifest, revision=rev.record(), sites=sites, source=rev.source,
                    procedures=signatures(self._space, rev), goals=goals(self._space, rev),
                    validation="typed", program_theorem="open")

    def _dependencies(self, rev):
        return dict(workspace=self._id, program=rev.program.id, contract=self._task.contract.id,
                    computation=self._task.computation.id, reference=self._task.reference_id)

    def _reject(self, data, exc):
        rev = self._versions[self._head]
        pointer = getattr(exc, "patch_path", exc.path if exc.path.startswith("/patch") else None)
        pointer = _location(pointer) if pointer else None
        editable = sorted(self._writable)
        if pointer is None and type(data) is dict and data.get("op") == "apply":
            patch = data.get("patch")
            if type(patch) is dict and type(patch.get("edits")) is list:
                # Some errors are reported at locked consumers of a modified value.
                # Keep that source location rather than claiming to know the cause.
                changed = {e["node"] for e in patch["edits"] if type(e) is dict
                           and type(e.get("node")) is str and e["node"] in self._writable}
                if changed:
                    editable = sorted(changed)
        if pointer and pointer.startswith("/patch/edits/"):
            index = pointer.split("/")[3]
            patch = data.get("patch") if type(data) is dict else None
            edits = patch.get("edits") if type(patch) is dict else None
            if index.isdigit() and type(edits) is list and int(index) < len(edits):
                edit = edits[int(index)]
                name = edit.get("node") if type(edit) is dict else None
                if type(name) is str and name in self._writable:
                    editable = [name]
        # The session cursor and ordinal identify this rejection without hashing a secret.
        goal = identity("agent-rejection.v2", [self._cursor, self._rejected])
        diagnostic = public_diagnostic(exc)
        row = dict(schema="orproof.diagnostic.v2", task=self._task.id, revision=rev.id,
                   status="rejected", scope="request", goal=goal, source=diagnostic["path"],
                   pointer=pointer, editable=editable, dependencies=self._dependencies(rev),
                   **diagnostic)
        self._rejected += 1
        self._failures.append(row)
        return dict(diagnostic=row)

    def handle(self, request):
        """Process one JSON value or UTF-8 line. Do not share mutable history with callers."""
        with self._lock:
            data = None
            try:
                raw = request if isinstance(request, bytes) else json.dumps(
                    request, allow_nan=False, separators=(",", ":")).encode("ascii")
                data = _decode(raw)
                result = self._dispatch(data)
                status = "ok"
            except Diagnostic as exc:
                result, status = self._reject(data, exc), "rejected"
            except (ValueError, RecursionError, TypeError) as exc:
                result = self._reject(None, Diagnostic("E_JSON", "/", "bounded JSON", type(exc).__name__))
                status = "rejected"
            remaining = dict(revisions=self._manifest["revisions"]-len(self._versions),
                             submissions=self._manifest["submissions"]-self._submitted)
            if self._review:
                remaining["checks"] = self._manifest["checks"]-self._spent()
            return deepcopy(dict(schema=SCHEMA, status=status, task=self._task.id, workspace=self._id,
                                 head=self._head, cursor=self._cursor, remaining=remaining, result=result))
