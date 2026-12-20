"""Pre-register and compare two deterministic branch controllers on the same fixed contract."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from core.agent import SCHEMA
from core.backends.discrete import observe_solves
from core.math import Diagnostic, fields, identity, load, loads
from core.mps import fingerprint
from core.synthesis.branch_policy import require, validate
from core.synthesis.branch_search import ARMS, choose, command, feedback
from formal import kernel
from formal.branch_cache import IMPORTS
from frontends.branch_agent import BranchWorkspace, sources
from frontends.mps import read_file, record, registered

PLAN = "orproof.branch-trial.v1"
REPORT = "orproof.branch-comparison.v1"


def register(raw, proposal, policy, recipe=None):
    validate(policy)
    require(not policy["request"]["actions"], "E_POLICY", "/actions", "empty seed tree", "preselected")
    names = ["core/backends/discrete.py", "core/backends/model.py", "core/synthesis/branch_search.py",
             "frontends/branch_trial.py", "formal/lean-toolchain", "formal/lakefile.toml"]
    names.extend("formal/ORProof/"+s+".lean" for s in IMPORTS)
    code = sources()
    code.update({s: kernel.digest((kernel.ROOT.parent/s).read_text(encoding="utf8")) for s in names})
    try:
        import z3
        solver = z3.get_version_string()
    except (ImportError, OSError):
        solver = None
    return dict(schema=PLAN, arms=list(ARMS), source=fingerprint(raw), proposal=proposal,
                recipe=None if recipe is None else fingerprint(recipe), policy=policy, code=code, solver=solver,
                pricing="inherit_then_repair_once", last_attempt="cold_check",
                comparison="verified_goal_then_original_bound", release="development_only")


def same(a, b, path):
    require(identity("branch.same", a) == identity("branch.same", b), "E_EVIDENCE", path,
            "identical reconstruction", "different")


def summary(reply):
    goal, bound = reply["goal"], reply["bound"]
    sign = 1 if goal["kind"] == "lower" else -1
    return dict(head=reply["head"], checkpoint=reply["checkpoint"], remaining=reply["remaining"],
                bound=bound, met=reply["met"], gap=reply["gap"],
                shortfall=max(0, sign*(goal["value"]-bound["value"])),
                open=[dict(path=g["path"], current=g["current"], needed=g["missing"])
                      for g in reply["obligations"]])


class TrialHost(BranchWorkspace):
    """The chooser sees only feedback(). The recorder separately observes host work."""

    def __init__(self, plan, raw, recipe, arm, state, expected=None):
        self.arm = arm
        self.rows = []
        self.times = []
        self.initial = None
        start = perf_counter_ns()
        super().__init__(raw, plan["proposal"], plan["policy"], state, recipe=recipe, expected=expected)
        if self.initial is None:
            self.initial = summary(self.inspect())
        self.startup = dict(elapsed_ns=perf_counter_ns()-start, restored_attempts=len(self.rows),
                            verification=self.times)
        with self._journal._connect() as db:
            db.execute("CREATE TABLE IF NOT EXISTS trial (id INTEGER PRIMARY KEY, pin TEXT, arm TEXT)")
            db.execute("CREATE TABLE IF NOT EXISTS observed (token TEXT PRIMARY KEY, data TEXT)")
            pin = identity(PLAN, plan)
            db.execute("INSERT OR IGNORE INTO trial VALUES (1,?,?)", (pin, arm))
            require(db.execute("SELECT pin,arm FROM trial WHERE id=1").fetchone() == (pin, arm),
                    "E_SCOPE", "/trial", "registered trial and arm", "different")

    def _certify(self, request, **opts):
        timing = {}
        self.times.append(timing)
        return super()._certify(request, timing=timing, **opts)

    def inspect(self):
        reply = self.handle(json.dumps(dict(schema=SCHEMA, op="inspect")).encode())
        require(reply["status"] == "ok", "E_EVIDENCE", "/inspect", "host feedback", reply["status"])
        return reply

    def next(self, reply):
        return choose(feedback(reply), self.arm, self.rows)

    def _append(self, choice, evidence):
        before = self.rows[-1]["after"] if self.rows else self.initial
        after = summary(self.inspect())
        sign = 1 if after["bound"]["kind"] == "lower" else -1
        change = sign*(after["bound"]["value"]-before["bound"]["value"])
        self.rows.append(dict(choice=choice, evidence=evidence, improvement=change, after=after))

    def _restore(self, data):
        """Recompute choices even when resuming a journal. Never run a recorded solver call."""
        if data.get("op") == "finish":
            require(self.rows and self.rows[-1]["evidence"] is None, "E_JOURNAL",
                    "/finish", "reserved attempt", "unexpected")
            result = super()._restore(data)
            self._append(self.rows.pop()["choice"], data["evidence"])
            return result
        reply = self.inspect()
        if self.initial is None:
            self.initial = summary(reply)
        choice = self.next(reply)
        require(choice is not None, "E_JOURNAL", "/history", "stop after final check", "extra action")
        same(command(reply, choice), data, "/decision")
        result = super()._restore(data)
        self._append(choice, None)
        return result

    def advance(self):
        start = perf_counter_ns()
        reply = self.inspect()
        choice = self.next(reply)
        if choice is None:
            return False
        cmd = command(reply, choice)
        payload = json.dumps(dict(cmd, schema=SCHEMA, cursor=reply["cursor"])).encode()
        self.times = []
        ready = perf_counter_ns()
        with observe_solves() as solves:
            out = self.handle(payload)
        done = perf_counter_ns()
        require(out["remaining"]["attempts"] == reply["remaining"]["attempts"]-1,
                "E_TRIAL", "/charge", "one reserved attempt", out["result"].get("diagnostic"))
        meter = dict(status=out["status"], diagnostic=out["result"].get("diagnostic"),
                     controller_ns=ready-start, host_ns=done-ready, verification=self.times,
                     backend=[{k: s[k] for k in ("calls", "status", "build_ns", "solve_ns")} for s in solves])
        with self._journal._connect() as db:
            require(self._journal._tail(db) == self._journal.end, "E_STALE", "/state", "exclusive writer", "changed")
            last = loads(db.execute("SELECT command FROM events WHERE seq=?", (self._journal.position,)).fetchone()[0])
            db.execute("INSERT INTO observed VALUES (?,?)", (out["checkpoint"], json.dumps(meter)))
        evidence = last["evidence"] if last["op"] == "finish" else None
        self._append(choice, evidence)
        return True

    def measurements(self):
        with self._journal._connect() as db:
            items = dict(db.execute("SELECT token,data FROM observed"))
        observations = [loads(items[r["after"]["checkpoint"]]) if r["after"]["checkpoint"] in items
                        else None for r in self.rows]
        return dict(startup=self.startup, attempts=observations,
                    missing=sum(v is None for v in observations),
                    calls=sum(b["calls"] for v in observations if v for b in v["backend"]),
                    lean_ns=sum(t.get("lean_ns", 0) for v in observations if v for t in v["verification"]))

    def trace(self):
        now = self.inspect()
        last = self.rows[-1] if self.rows else None
        stop = "paused"
        if last and last["choice"]["op"] == "check":
            stop = last["choice"]["reason"]["rule"] if last["evidence"] is not None else "check_incomplete"
        return dict(arm=self.arm, task=now["task"], initial=self.initial, history=self.rows,
                    final=summary(now), stop=stop, checked=stop not in ("paused", "check_incomplete"))

    def replay(self, trace):
        """Execute generated reservations and validate saved witnesses in a fresh workspace."""
        history = trace["history"]
        require(type(history) is list and len(history) <= self._policy["attempts"], "E_BUDGET",
                "/history", "within registered attempts", "invalid")
        for i, row in enumerate(history):
            reply = self.inspect()
            choice = self.next(reply)
            require(choice is not None, "E_EVIDENCE", "/history", "no extra transitions", i)
            same(choice, row["choice"], f"/history/{i}/choice")
            self._restore(command(reply, choice))
            if row["evidence"] is not None:
                self._restore(dict(op="finish", evidence=row["evidence"]))
            same(row, self.rows[-1], f"/history/{i}")
        same(trace, self.trace(), "/trace")


def compare(traces):
    first, second = traces
    for key in ("initial", "task"):
        same(first[key], second[key], "/comparison/"+key)
    a, b = first["final"], second["final"]
    sign = 1 if a["bound"]["kind"] == "lower" else -1
    if not all(r["checked"] for r in traces):
        return dict(status="incomplete")
    gain = sign*(b["bound"]["value"]-a["bound"]["value"])
    return dict(status="checked", met=[a["met"], b["met"]], original_gain=gain,
                shortfall=[a["shortfall"], b["shortfall"]], open_counts=[len(a["open"]), len(b["open"])],
                improved=[r["initial"]["bound"] != r["final"]["bound"] for r in traces],
                qualified=[r["arm"] for r in traces if r["final"]["met"]])


def run(plan, raw, recipe, directory, *, steps=None, previous=None, recover=False):
    same(plan, register(raw, plan["proposal"], plan["policy"], recipe), "/registration")
    require(steps is None or type(steps) is int and steps > 0, "E_BUDGET", "/steps", "positive", steps)
    directory = Path(directory)
    if previous is None and not recover:
        directory.mkdir(parents=True, exist_ok=False)
    elif previous is not None:
        same(previous["pin"], identity(PLAN, plan), "/resume/pin")
        require(len(previous["traces"]) == len(ARMS), "E_EVIDENCE", "/resume", "both arms", "missing")
        same(previous["comparison"], compare(previous["traces"]), "/resume/comparison")
    if previous is not None or recover:
        require(all((directory/(arm+".sqlite")).is_file() for arm in ARMS), "E_SCOPE", "/state",
                "both original journals", "missing")
    traces, work = [], []
    hosts = []
    for i, arm in enumerate(ARMS):
        prior = previous["traces"][i] if previous is not None else None
        expected = prior["final"]["checkpoint"] if prior else None
        host = TrialHost(plan, raw, recipe, arm, directory/(arm+".sqlite"), expected)
        if prior:
            same(prior, host.trace(), "/resume/history")
        hosts.append(host)
    for host in hosts:
        for _ in range(steps or plan["policy"]["attempts"]):
            if not host.advance():
                break
        traces.append(host.trace())
        work.append(host.measurements())
    return dict(schema=REPORT, pin=identity(PLAN, plan), traces=traces, comparison=compare(traces),
                observations=work)


def replay(plan, raw, recipe, report):
    rebuilt = register(raw, plan["proposal"], plan["policy"], recipe)
    # A verifier need not have the candidate generator installed.
    same(plan, dict(rebuilt, solver=plan["solver"]), "/registration")
    fields(report, "/report", ("schema", "pin", "traces", "comparison", "observations"))
    same([report["schema"], report["pin"]], [REPORT, identity(PLAN, plan)], "/report")
    require(type(report["traces"]) is list and len(report["traces"]) == len(ARMS),
            "E_EVIDENCE", "/traces", "both arms in order", "invalid")
    with TemporaryDirectory() as tmp, observe_solves() as solves:
        for arm, trace in zip(ARMS, report["traces"]):
            TrialHost(plan, raw, recipe, arm, Path(tmp)/(arm+".sqlite")).replay(trace)
        same(solves, [], "/replay/backend")
    result = compare(report["traces"])
    same(result, report["comparison"], "/comparison")
    return dict(status="replayed", comparison=result, solver_calls=0, observations="not_verified")


def save(path, data):
    with path.open("x", encoding="utf8", newline="\n") as out:
        json.dump(data, out, sort_keys=True, separators=(",", ":"), allow_nan=False)
        out.write("\n")


def pinned(path, expected, schema):
    value = record(path)
    digest = identity(schema, value)
    require(expected == digest, "E_STALE", "/pin", expected, digest)
    return value


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="op", required=True)
    for op in ("register", "run", "replay"):
        p = subs.add_parser(op)
        source = p.add_mutually_exclusive_group(required=True)
        source.add_argument("--source", type=Path)
        source.add_argument("--p0033", type=Path)
        p.add_argument("--plan", type=Path, help="affine mapping")
        p.add_argument("--registration", type=Path, required=True)
        if op == "register":
            p.add_argument("--proposal", type=Path, required=True)
            p.add_argument("--policy", type=Path, required=True)
        else:
            p.add_argument("--pin", required=True)
            p.add_argument("--report", type=Path, required=True)
            p.add_argument("--expect-report", required=op == "replay")
        if op == "run":
            p.add_argument("--state", type=Path, required=True)
            p.add_argument("--steps", type=int, help="maximum new attempts per arm")
            mode = p.add_mutually_exclusive_group()
            mode.add_argument("--resume", type=Path, help="last report, requires --expect-report")
            mode.add_argument("--recover", action="store_true", help="rebuild after crash from host journals")
    args = parser.parse_args(argv)
    try:
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        recipe = read_file(args.plan) if args.plan else None
        if args.op == "register":
            plan = register(raw, record(args.proposal), record(args.policy), recipe)
            save(args.registration, plan)
            result = dict(status="registered", pin=identity(PLAN, plan))
        else:
            plan = pinned(args.registration, args.pin, PLAN)
            if args.op == "replay":
                result = replay(plan, raw, recipe, pinned(args.report, args.expect_report, REPORT))
            else:
                require(not args.report.exists(), "E_SCOPE", "/report", "new report path", "occupied")
                require(bool(args.resume) == bool(args.expect_report), "E_SCOPE", "/resume",
                        "report and external digest together", "missing one")
                previous = pinned(args.resume, args.expect_report, REPORT) if args.resume else None
                report = run(plan, raw, recipe, args.state, steps=args.steps, previous=previous, recover=args.recover)
                save(args.report, report)
                result = dict(status="recorded", digest=identity(REPORT, report), comparison=report["comparison"],
                              stops=[r["stop"] for r in report["traces"]],
                              calls=[w["calls"] for w in report["observations"]])
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (TimeoutExpired, RuntimeError, OSError, ValueError, TypeError, IndexError, KeyError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 1
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
