"""Serve constrained, replayable edits on one host-owned integer branch contract."""
from copy import copy, deepcopy
from dataclasses import dataclass, replace
import json
from pathlib import Path
from secrets import token_hex
from subprocess import TimeoutExpired
import sys
from threading import Lock

from core.agent import MAX_BYTES, SCHEMA, _decode, public_diagnostic
from core.math import Diagnostic, fields, identity
from core.mps import fingerprint
from core.semantics import reify
from core.synthesis.branch_policy import authorize, explain, materialize, require, validate
from core.transforms.symbolic import endpoints
from core.verified_journal import VerifiedJournal, checkpoint
from formal import kernel
from formal.branch_bound import certify
from formal.branch_cache import Session
from frontends.agent import AgentParser, serve
from frontends.mps import read_file, record, registered

WRITES = ("apply", "check", "undo")


def sources():
    root = kernel.ROOT.parent
    names = ["frontends/branch_agent", "core/agent", "core/journal", "core/verified_journal",
             "core/math/data", "core/semantics", "core/mps", "core/transforms/fixed",
             "core/transforms/symbolic", "core/synthesis/branch_policy", "core/synthesis/branch_bound",
             "formal/kernel", "formal/branch_bound", "formal/branch_cache", "formal/symbolic_map",
             "formal/mps", "formal/semantics"]
    return {name: kernel.digest((root/(name+".py")).read_text(encoding="utf8")) for name in names}


@dataclass(frozen=True)
class State:
    stack: tuple
    attempts: int
    splits: int
    pending: object = None

    @property
    def current(self):
        return self.stack[-1]


class BranchWorkspace:
    """A durable charge precedes each attempt. Only checked results advance the proof stack."""

    def __init__(self, raw, proposal, policy, state, *, recipe=None, expected=None):
        validate(policy)
        self._lock = Lock()
        self._session = token_hex(16)
        self._policy = deepcopy(policy)
        self._raw, self._proposal = bytes(raw), deepcopy(proposal)
        _, dst, _, _, self._recipe = endpoints(self._raw, recipe)
        self._target = reify(dst)
        self._cache = Session()
        seed = self._certify(self._policy["request"], session=self._cache)
        self._state = State((seed,), 0, len(seed["request"]["actions"]))
        manifest = dict(schema="orproof.branch-agent.v1", source=fingerprint(raw), recipe=seed["recipe"],
                        policy=self._policy, seed=seed["id"], sources=sources())
        journal = VerifiedJournal(state, manifest)
        self._task = self._token = journal.scope
        self._journal = None
        self._last = None
        end = journal.rebuild(3*policy["attempts"], MAX_BYTES, self._restore, expected)
        require(end == self._token, "E_EVIDENCE", "/state", "identical checkpoint", end)
        self._journal = journal

    def _certify(self, request, **opts):
        return certify(self._raw, self._proposal, request, recipe=self._recipe,
                       rule=self._policy["rule"], **opts)

    @property
    def _cursor(self):
        return identity("branch.cursor.v1", [self._session, self._token])

    @property
    def _remaining(self):
        return dict(attempts=self._policy["attempts"]-self._state.attempts,
                    splits=self._policy["request"]["budget"]["splits"]-self._state.splits)

    def _restore(self, command):
        return self._transition(command, restoring=True)

    def _transition(self, command, *, restoring=False):
        state = self._state
        current = state.current
        op = command.get("op")
        cache = self._cache
        stats = None
        if op in WRITES:
            keys = ("op", "task", "base")
            fields(command, "", keys+("patch",) if op == "apply" else keys)
            require(command["task"] == self._task, "E_SCOPE", "/task", self._task, command["task"])
            require(command["base"] == current["id"], "E_STALE", "/base", current["id"], command["base"])
            if op == "undo":
                require(len(state.stack) > 1, "E_ROOT", "/base", "revision with a parent", current["id"])
                new = replace(state, stack=state.stack[:-1], pending=None)
            else:
                require(self._remaining["attempts"] > 0, "E_BUDGET", "/attempts", "unused attempt", 0)
                split = False
                if op == "apply":
                    authorize(current, self._policy["permissions"], self._remaining, command["patch"])
                    split = command["patch"]["kind"] == "split"
                new = replace(state, attempts=state.attempts+1, splits=state.splits+int(split), pending=command)
        else:
            # This internal event cannot be posted through the agent protocol.
            require(op == "finish" and state.pending is not None, "E_JOURNAL",
                    "/state/command", "completion of a reserved attempt", op)
            fields(command, "", ("op", "evidence"))
            saved = command["evidence"]
            require(type(saved) is dict, "E_JOURNAL", "/evidence", "object", type(saved).__name__)
            if state.pending["op"] == "check":
                fields(saved, "/evidence", ())
                self._certify(current["request"], replay=current)
                stats = dict(cold_match=True)
                new = replace(state, pending=None)
            else:
                req, evidence = materialize(current, self._target, state.pending["patch"],
                                            saved=saved if restoring else None)
                command = dict(op=op, evidence=evidence)
                require(len(json.dumps(command).encode()) <= MAX_BYTES, "E_BUDGET", "/evidence",
                        MAX_BYTES, "oversize")
                # Session commits replace the module and declaration maps. Stage in a
                # separate session until the monotonicity and SQLite CAS checks pass.
                cache = copy(cache)
                candidate = self._certify(req, session=cache)
                prev = current["tree"]["normalized"]
                require(candidate["tree"]["normalized"] >= prev, "E_REGRESSION",
                        "/patch", dict(min_normalized=prev), candidate["tree"]["normalized"])
                require(candidate["id"] != current["id"], "E_UNCHANGED", "/patch",
                        "changed certificate or split", current["id"])
                stats = dict(checked=cache.last["checked"], reused=cache.last["reused"],
                             fallback=[k for k, v in evidence.items() if v is None])
                new = replace(state, stack=state.stack+(candidate,), pending=None)

        head = new.current["id"]
        result = dict(attempts=new.attempts, splits=new.splits, pending=new.pending is not None,
                      depth=len(new.stack)-1, bound=new.current["tree"]["original_bound"])
        token = checkpoint(self._token, command, head, result)
        if self._journal is not None:
            self._journal.commit(command, head, result, token)
        self._state, self._token, self._cache, self._last = new, token, cache, stats
        return head, result

    def _dispatch(self, data):
        require(type(data) is dict and data.get("schema") == SCHEMA, "E_SCHEMA", "/schema", SCHEMA, "invalid")
        op = data.get("op")
        if op in ("inspect", "report"):
            fields(data, "", ("op", "schema"))
            if op == "report":
                return dict(receipt=self._state.current)
            return dict(policy=self._policy, target=self._target, clauses=self._state.current["clauses"],
                        request=self._state.current["request"], proposal=self._proposal)
        require(op in WRITES, "E_OPERATION", "/op", [*WRITES, "inspect", "report"], op)
        require(data.get("cursor") == self._cursor, "E_STALE", "/cursor", self._cursor, data.get("cursor"))
        self._transition({k: v for k, v in data.items() if k not in ("cursor", "schema")})
        if op != "undo":
            self._transition(dict(op="finish", evidence={}))
        return dict(proof=self._last)

    def handle(self, line):
        with self._lock:
            try:
                result = self._dispatch(_decode(line))
                status = "ok"
            except Diagnostic as exc:
                status, result = "rejected", dict(diagnostic=public_diagnostic(exc))
            except (TimeoutExpired, RuntimeError, OSError, ValueError, RecursionError) as exc:
                status, result = "open", dict(diagnostic=dict(code="E_INTERRUPTED", path="",
                                                            actual=type(exc).__name__))
            current = self._state.current
            tree = current["tree"]
            goals = explain(current, self._policy["permissions"], self._remaining)
            return deepcopy(dict(schema=SCHEMA, status=status, task=self._task, head=current["id"],
                                 cursor=self._cursor, checkpoint=self._token, remaining=self._remaining,
                                 pending=self._state.pending, undo=len(self._state.stack) > 1,
                                 goal=current["request"]["goal"], met=tree["met"], bound=tree["original_bound"],
                                 gap=tree["gap"], obligations=goals, result=result))


def main(argv=None):
    parser = AgentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("source", type=Path, nargs="?")
    source.add_argument("--p0033", type=Path)
    parser.add_argument("--plan", type=Path)
    parser.add_argument("--proposal", type=Path, required=True)
    parser.add_argument("--policy", type=Path, required=True)
    parser.add_argument("--state", type=Path, required=True)
    parser.add_argument("--expect-state")
    args = parser.parse_args(argv)
    try:
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        workspace = BranchWorkspace(raw, record(args.proposal), record(args.policy), args.state,
                                    recipe=read_file(args.plan) if args.plan else None, expected=args.expect_state)
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=public_diagnostic(exc))))
        return 1
    except (TimeoutExpired, OSError, RuntimeError, ValueError) as exc:
        print(json.dumps(dict(status="open", error=type(exc).__name__)))
        return 1
    serve(workspace, sys.stdin.buffer, sys.stdout)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
