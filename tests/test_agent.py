"""P6-01. Drive the same protocol through the host API and the JSON Lines process."""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from io import BytesIO, StringIO
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from core.agent import MAX_BYTES, SCHEMA, Workspace
from core.math import load
from core.synthesis.patches import Space, Slot
from frontends.agent import serve
from library.schedule_search import schedule_space
from tests.test_synthesis import EX, ROOT, SCAN, SEED, TASK, fill


def message(op, **args):
    return dict(schema=SCHEMA, op=op, **args)


def score(value):
    return dict(node="preference", op="fill", expression=value)


def submit(current, *edits):
    patch = dict(SCAN, task=current["task"], base=current["head"], edits=list(edits))
    return message("apply", cursor=current["cursor"], patch=patch)


def undo(current):
    return message("undo", cursor=current["cursor"], task=current["task"], base=current["head"])


class Agent(TestCase):
    def setUp(self):
        self.space = schedule_space(TASK, SEED)
        self.workspace = Workspace(self.space)
        self.send = self.workspace.handle
        self.seed = self.send(message("inspect"))

    def reject(self, request, code, current=None):
        current = current or self.seed
        report = self.send(request)
        self.assertEqual(report["status"], "rejected")
        for key in ("head", "cursor", "remaining"):
            self.assertEqual(report[key], current[key])
        diagnostic = report["result"]["diagnostic"]
        self.assertEqual(diagnostic["code"], code)
        self.assertEqual(diagnostic["schema"], "orproof.diagnostic.v2")
        return diagnostic

    def test_dynamic_context_and_goal_sources(self):
        report = self.seed["result"]
        self.assertEqual(report["source"], SEED)
        self.assertEqual(report["sites"]["preprocess"]["roots"], [])
        self.assertNotIn("first", report["sites"]["position"]["context"])
        self.assertEqual(report["sites"]["preference"]["expected"], "Rat")
        self.assertFalse(report["procedures"][0]["callable_from_edits"])
        child = self.send(submit(self.seed, *SCAN["edits"]))
        self.assertEqual(child["head"], load(EX/"synthesis/constant.patch.json")["base"])
        self.assertEqual(child["result"]["program_theorem"], "open")
        focus = self.send(message("inspect", node="position"))["result"]["sites"]
        self.assertEqual(list(focus), ["position"])
        self.assertEqual(focus["position"]["context"]["first"], "Nat")
        goals = {x["kind"]: x for x in child["result"]["goals"]}
        self.assertEqual(goals["guard_domain"]["sites"], [])
        info = self.send(message("explain", revision=child["head"], goal=goals["score_domain"]["id"]))
        self.assertEqual(info["result"]["editable"], ["preference"])
        self.assertEqual(info["result"]["goal"]["source"], "/body/9/4/3/4")
        self.reject(message("explain", revision=self.seed["head"], goal=goals["score_domain"]["id"]),
                    "E_GOAL", child)

    def test_permission_and_scope_failures_are_atomic(self):
        for locked in ("contract", "assumptions", "rules", "trust", "reference", "budget", "evaluation"):
            req = submit(self.seed, score(0), fill(locked, []))
            self.reject(req, "E_PERMISSION")
            self.reject(dict(submit(self.seed, score(0)), **{locked: []}), "E_UNKNOWN")
        self.reject(submit(self.seed, score(0), score(1)), "E_DUPLICATE")
        self.reject(submit(self.seed, dict(score(1), reads=["plan"])), "E_UNKNOWN")
        self.reject(submit(self.seed, score(["at", "plan", 0])), "E_PERMISSION")
        self.reject(submit(self.seed, fill("preprocess", [["update", [[["at", "load", 0], 1]]]])), "E_WRITE")
        req = submit(self.seed, score(0))
        req["patch"]["task"] = "another"
        self.reject(req, "E_SCOPE")
        history = self.send(message("history"))["result"]
        self.assertEqual(len(history["revisions"]), 1)
        self.assertFalse(history["moves"])
        self.assertEqual(self.send(message("inspect")), self.seed)

    def test_conflict_after_undo_and_concurrent_apply(self):
        requests = [submit(self.seed, score(x)) for x in (0, 1)]
        with ThreadPoolExecutor(max_workers=2) as pool:
            results = list(pool.map(self.send, requests))
        self.assertCountEqual([r["status"] for r in results], ["ok", "rejected"])
        child = next(r for r in results if r["status"] == "ok")
        self.reject(dict(requests[0], cursor=child["cursor"]), "E_STALE", child)
        self.reject(dict(undo(child), base=self.seed["head"]), "E_STALE", child)
        self.reject(dict(undo(child), task="other"), "E_SCOPE", child)
        restored = self.send(undo(child))
        self.assertEqual(restored["head"], self.seed["head"])
        self.assertNotEqual(restored["cursor"], self.seed["cursor"])
        self.reject(requests[0], "E_STALE", restored)
        self.reject(undo(restored), "E_ROOT", restored)

    def test_branch_history_and_detached_snapshots(self):
        req = submit(self.seed, *deepcopy(SCAN["edits"]))
        child = self.send(req)
        original = self.send(message("inspect"))
        req["patch"]["edits"].clear()
        child["result"]["revision"]["patch"].clear()
        self.space.seed.source.clear()
        returned = self.send(message("inspect"))
        returned["result"]["source"]["body"].clear()
        returned["result"]["sites"]["position"]["value"].clear()
        self.assertEqual(self.send(message("inspect")), original)
        second = self.send(submit(child, score(0)))
        restored = self.send(undo(second))
        self.assertEqual(restored["head"], child["head"])
        sibling = self.send(submit(restored, score(1)))
        prior = self.send(message("inspect", revision=second["head"]))
        self.assertEqual(prior["result"]["sites"]["preference"]["value"], 0)
        self.assertEqual(prior["head"], sibling["head"])
        changes = self.send(message("compare", base=second["head"], revision=sibling["head"]))["result"]
        self.assertEqual(changes["sites"], ["preference"])
        self.assertEqual(changes["affected"], ["Greedy"])
        self.assertEqual(len(self.send(message("history"))["result"]["revisions"]), 4)

    def test_frozen_policy_and_session_cursor(self):
        rules = [dict(name="test", revision=1)]
        other = Workspace(self.space, writable=["preference"], rules=rules)
        rules.clear()
        start = other.handle(message("inspect"))
        self.assertTrue(start["result"]["manifest"]["rules"])
        self.assertFalse(start["result"]["sites"]["helpers"]["writable"])
        req = submit(start, score(1), *SCAN["edits"])
        blocked = other.handle(req)
        self.assertEqual(blocked["result"]["diagnostic"]["code"], "E_PERMISSION")
        self.assertEqual(blocked["cursor"], start["cursor"])
        self.assertEqual(other.handle(submit(start, score(0)))["status"], "ok")
        self.reject(submit(start, score(1)), "E_STALE")
        for options in ({}, {"evaluation": {"round": 2}}, {"rules": ["withdrawn"]}):
            first = Workspace(self.space, **options).handle(message("inspect"))
            self.assertEqual(first["workspace"] == self.seed["workspace"], not options)
            self.reject(submit(first, score(1)), "E_STALE")

    def test_repair_from_patch_pointer(self):
        request = submit(self.seed, *deepcopy(SCAN["edits"]), score(["+", 1, True]))
        issue = self.reject(request, "E_TYPE")
        self.assertEqual(issue["source"], "/body/9/4/3/4/2")
        self.assertEqual(issue["pointer"], "/patch/edits/2/expression/2")
        self.assertEqual(issue["editable"], ["preference"])
        self.assertNotIn("request", issue)
        correction = deepcopy(request)
        path = issue["pointer"].split("/")[1:]
        target = correction
        for k in path[:-1]:
            target = target[int(k)] if type(target) is list else target[k]
        target[int(path[-1])] = "machine"
        child = self.send(correction)
        self.assertEqual(child["status"], "ok")
        why = self.send(message("explain", revision=issue["revision"], goal=issue["goal"]))
        self.assertEqual(why["result"]["diagnostic"], issue)
        self.assertEqual(why["head"], child["head"])

    def test_locked_consumer_stays_distinct_from_bad_input(self):
        error = self.reject(submit(self.seed, fill("position", [["let", "j", True]])), "E_TYPE")
        self.assertEqual(error["editable"], ["position"])
        self.assertIsNone(error["pointer"])
        self.assertTrue(error["source"].startswith("/body/5/4/3/"))
        error = self.reject(submit(self.seed, fill("position", [["let", "j", "first"]])), "E_UNBOUND")
        self.assertEqual(error["pointer"], "/patch/edits/0/body/0/2")

    def test_callee_change_affects_callers(self):
        helper = dict(name="Copy", params=[["k", "Nat"]], result="Nat", requires=[], ensures=[],
                      decreases=None, body=[["return", "k"]])
        a = self.send(submit(self.seed, fill("helpers", [helper]),
                             fill("position", [["call", "j", "Copy", ["i"]]])))
        helper["body"] = [["return", ["+", "k", 0]]]
        b = self.send(submit(a, fill("helpers", [helper])))
        self.assertEqual(b["result"]["changes"]["declarations"], ["Copy"])
        self.assertEqual(b["result"]["changes"]["affected"], ["Copy", "Greedy"])

    def test_helper_cannot_expand_caller_reads(self):
        template = deepcopy(SEED)
        template["procedures"].append(Slot("helpers", "procedures", [], ("n", "p"), ("return",), 8))
        template["body"].insert(0, Slot("setup", "statements", [], ("n",), ("call",), 8))
        host = Workspace(Space(TASK, template))
        start = host.handle(message("inspect"))
        helper = dict(name="Read", params=[], result="Nat", requires=[], ensures=[],
                      decreases=None, body=[["return", ["at", "p", 0]]])
        req = submit(start, fill("helpers", [helper]), fill("setup", [["call", "x", "Read", []]]))
        error = host.handle(req)["result"]["diagnostic"]
        self.assertEqual((error["code"], error["actual"]), ("E_PERMISSION", "string"))
        self.assertEqual(error["pointer"], "/patch/edits/1/body/0")
        helper["body"] = [["return", "n"]]
        self.assertEqual(host.handle(req)["status"], "ok")

    def test_limits_preserve_undo_and_history(self):
        other = Workspace(self.space, revisions=2, submissions=2)
        start = other.handle(message("inspect"))
        child = other.handle(submit(start, score(0)))
        blocked = other.handle(submit(child, score(1)))
        self.assertEqual(blocked["result"]["diagnostic"]["code"], "E_BUDGET")
        restored = other.handle(undo(child))
        again = other.handle(submit(restored, score(0)))
        self.assertEqual(again["head"], child["head"])
        self.assertEqual(again["remaining"], {"revisions": 0, "submissions": 0})
        restored = other.handle(undo(again))
        self.assertEqual(restored["head"], start["head"])
        self.assertEqual(other.handle(submit(restored, score(0)))["status"], "rejected")

    def test_rejected_data_never_enters_diagnostics_history_or_explain(self):
        marker = "ORPROOF_SYNTHETIC_DATA_497185"
        requests = [
            message("inspect", private_note=marker),
            message("inspect", **{marker: True}),
            message(marker),
            message("inspect", revision=marker),
            submit(self.seed, score(marker)),
            submit(self.seed, score({"name":marker})),
            ('{"'+marker+'":0,"'+marker+'":1}').encode(),
        ]
        ids = set()
        for request in requests:
            row = self.send(request)
            self.assertEqual(row["status"], "rejected")
            failure = row["result"]["diagnostic"]
            self.assertNotIn("request", failure)
            self.assertNotIn(marker, json.dumps(row))
            ids.add(failure["goal"])
            detail = self.send(message("explain", revision=row["head"], goal=failure["goal"]))
            self.assertEqual(detail["result"]["diagnostic"], failure)
            self.assertNotIn(marker, json.dumps(detail))
        history = self.send(message("history"))
        self.assertEqual(len(ids), len(requests))
        self.assertEqual(history["result"]["rejected"], len(requests))
        self.assertNotIn(marker, json.dumps(history))
        self.assertEqual(self.send(message("inspect")), self.seed)

    def test_host_failures_hide_private_paths_and_arguments(self):
        marker = "ORPROOF_SYNTHETIC_PRIVATE_PATH_92870"
        with TemporaryDirectory() as tmp:
            source = str(Path(tmp)/(marker+".json"))
            state = Path(tmp)/"unused.sqlite"
            for module, args in (
                    ("agent", ["--problem",source]),
                    ("branch_agent", [source,"--proposal",source,"--policy",source])):
                for extra, expected in (([],1), (["--"+marker],2)):
                    with self.subTest(module=module, exit=expected):
                        cmd = [sys.executable,"-B","-X","utf8","-m","frontends."+module,
                               *args,"--state",str(state),*extra]
                        proc = subprocess.run(cmd,capture_output=True,timeout=60,cwd=ROOT)
                        self.assertEqual(proc.returncode, expected)
                        self.assertNotIn(marker.encode(),proc.stdout+proc.stderr)
                        self.assertNotIn(tmp.encode(),proc.stdout+proc.stderr)
                        if expected == 2:
                            self.assertEqual(json.loads(proc.stderr)["diagnostic"]["code"], "E_ARGUMENT")
                        self.assertFalse(state.exists())

    def test_bad_frames_do_not_pollute_stream(self):
        valid = json.dumps(message("inspect")).encode()+b"\n"
        stream = BytesIO(b"\xff\n" + b"x"*(MAX_BYTES+1) + valid +
                         b'{"a":1,"a":2}\n' + b"["*70 + b"]"*70 + b"\n" + valid)
        output = StringIO()
        serve(self.workspace, stream, output)
        rows = [json.loads(line) for line in output.getvalue().splitlines()]
        self.assertEqual([r["result"]["diagnostic"]["code"] for r in rows[:-1]],
                         ["E_ENCODING", "E_BUDGET", "E_DUPLICATE", "E_BUDGET"])
        self.assertEqual(rows[-1]["cursor"], self.seed["cursor"])

    def test_second_domain_json_lines(self):
        command = [sys.executable, "-B", "-m", "frontends.agent",
                   "--problem", "examples/step_capacity.json", "--contract", "examples/contracts/family_optimal.json",
                   "--analysis", "examples/analysis/increments.json", "--program", "examples/program/increments.orp"]
        with subprocess.Popen(command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
            def send(data):
                print(json.dumps(data), file=proc.stdin, flush=True)
                return json.loads(proc.stdout.readline())

            initial = send(message("inspect"))
            site, = initial["result"]["sites"].values()
            self.assertEqual(site["context"], {"capacity": "Nat", "count": "Nat", "delta": "Nat"})
            self.assertTrue(initial["result"]["manifest"]["rules"])
            req = submit(initial, dict(score(["-", 2, "delta"]), node=site["name"]))
            changed = send(req)
            self.assertEqual(changed["result"]["changes"]["affected"], ["Increase"])
            self.assertEqual(send(undo(changed))["head"], initial["head"])
            proc.stdin.close()
            self.assertEqual(proc.wait(timeout=10), 0)
