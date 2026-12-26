"""Adversarial protocol tests and end-to-end Lean checks for fixed branch policies."""
import json
import os
from pathlib import Path
from contextlib import closing
import sqlite3
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.agent import SCHEMA
from core.math import Diagnostic
from core.synthesis.branch_policy import POLICY, validate
from examples.agent.branch import check_repair, connect, run
from frontends.branch_agent import BranchWorkspace
from frontends.mps import PILOT
from tests.test_branch_bound import BASE, RAW, SOLVER, plan
from tests.test_branch_review import SPLIT, WEAK, request


def policy():
    return dict(schema=POLICY, request=request(WEAK), rule="bound.v1", attempts=3,
                permissions=dict(weights=["L"], split=["L"]))


def send(host, op="inspect", at=None, **more):
    data = dict(schema=SCHEMA, op=op)
    if at:
        data.update(cursor=at["cursor"], task=at["task"], base=at["head"])
    data.update(more)
    return host.handle(json.dumps(data).encode())


FIX = dict(kind="weights", path="L", method="provided", weights=SPLIT["left"])


class Contracts(TestCase):
    def test_exact_permissions_and_seed(self):
        validate(policy())
        for key, value in (("attempts", True), ("rule", "bad"),
                           ("request", plan(dict(path="", variable="y1", cut=0, method="dual"))),
                           ("permissions", dict(weights=[""], split=[])),
                           ("permissions", dict(weights=["L", "L"], split=["LR"])),
                           ("permissions", dict(weights=["L*"], split=[]))):
            with self.assertRaises(Diagnostic):
                validate(dict(policy(), **{key: value}))


class Protocol(TestCase):
    def test_client_uses_authorized_leaf_after_redaction(self):
        diagnostic = dict(code="E_CORRESPONDENCE", path="/patch/weights", expected="integer", actual="string")
        actions = [dict(path="", left=[0], right=[0]), dict(path="L", left=[0,0], right=[0,0,0])]
        start = dict(result=dict(request=dict(actions=actions)))
        leaf = dict(path="LR",source="/request/actions/1/right")
        check_repair(start,leaf,diagnostic,[1,2,3])
        for target, error, weights in (
                (leaf,dict(diagnostic,expected=2),[1,2]),
                (leaf,dict(diagnostic,code="E_PERMISSION"),[1,2,3]),
                (leaf,dict(diagnostic,path="/patch"),[1,2,3]),
                (dict(leaf,source="/request/actions/0/right"),diagnostic,[1]),
                (dict(leaf,path="LL"),diagnostic,[1,2]),
                (leaf,diagnostic,"123")):
            with self.assertRaises(RuntimeError):
                check_repair(start,target,error,weights)

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.path = self.root/"state.sqlite"

    def host(self, spec=None, **kw):
        return BranchWorkspace(RAW, BASE, spec or policy(), self.path, **kw)

    def test_json_repair_check_undo_restart(self):
        for name, data in (("policy", policy()), ("proposal", BASE)):
            (self.root/name).write_text(json.dumps(data))
        (self.root/"model").write_bytes(RAW)
        args = [self.root/"model", "--policy", self.root/"policy", "--proposal", self.root/"proposal",
                "--state", self.path]
        with connect(args) as agent:
            start, bad, repaired, checked, undone = run(agent, FIX["weights"])
            self.assertEqual(bad["result"]["diagnostic"], dict(code="E_CORRESPONDENCE",
                             path="/patch/weights",expected="integer",actual="string"))
            leaf, = start["obligations"]
            self.assertEqual((leaf["source"], leaf["current"]["value"], leaf["missing"]["value"]),
                             ("/request/actions/0/left", 2, 3))
            self.assertEqual(bad["remaining"]["attempts"], 2)
            self.assertTrue(repaired["met"])
            self.assertEqual(repaired["gap"], 0)
            self.assertIn("leaf/R", repaired["result"]["proof"]["reused"])
            self.assertEqual(repaired["head"], checked["head"])
            self.assertEqual(undone["obligations"][0]["allowed"], [])
            self.assertFalse(undone["met"])
            self.assertEqual(undone["bound"]["value"], 19)
            stale = agent("apply", start, patch=FIX)
            self.assertEqual(stale["result"]["diagnostic"]["code"], "E_STALE")
        with connect([*args, "--expect-state", undone["checkpoint"]]) as agent:
            again = agent("inspect")
            for key in ("remaining", "obligations", "head", "checkpoint"):
                self.assertEqual(again[key], undone[key])
            self.assertNotEqual(again["cursor"], undone["cursor"])
            retry = agent("apply", again, patch=FIX)
            self.assertEqual(retry["result"]["diagnostic"]["code"], "E_BUDGET")

    def test_locked_contract_stale_and_interruption(self):
        spec = policy()
        h = self.host(spec)
        spec["permissions"]["weights"].append("R")
        a = send(h)
        marker = "ORPROOF_SYNTHETIC_UNKNOWN_OPERATION_417"
        invalid = send(h, marker)
        self.assertEqual(invalid["result"]["diagnostic"]["code"], "E_OPERATION")
        self.assertNotIn(marker, json.dumps(invalid))
        self.assertEqual(invalid["checkpoint"], a["checkpoint"])
        a["result"]["request"]["goal"]["value"] = 100
        a["result"]["policy"]["attempts"] = 100
        for data in [dict(patch=FIX, goal=0), dict(patch=dict(FIX, budget={})), dict(patch=FIX, rule="other"),
                     dict(patch=dict(FIX, path="R")), dict(patch=dict(FIX, path="LL")),
                     dict(patch=dict(FIX, proposal={})), dict(base=0, patch=FIX), dict(task="other", patch=FIX),
                     dict(patch=dict(kind="split", path="L", method="reuse", variable="y0", cut=4))]:
            r = send(h, "apply", a, **data)
            self.assertEqual(r["status"], "rejected")
            self.assertEqual(r["checkpoint"], a["checkpoint"])
        self.assertEqual(send(h, "finish", a, evidence={})["status"], "rejected")
        self.assertEqual(send(h)["goal"]["value"], 14)
        with patch("formal.branch_cache._compile", side_effect=TimeoutExpired("lean", 1)):
            b = send(h, "apply", a, patch=FIX)
        self.assertEqual((b["status"], b["head"]), ("open", a["head"]))
        self.assertNotEqual(b["cursor"], a["cursor"])
        self.assertEqual(send(h, "apply", a, patch=FIX)["result"]["diagnostic"]["path"], "/cursor")
        with self.assertRaisesRegex(Diagnostic, "E_STALE"):
            self.host(expected=a["checkpoint"])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            self.host(dict(policy(), attempts=4))
        restored = self.host(expected=b["checkpoint"])
        c = send(restored)
        self.assertEqual(c["remaining"]["attempts"], 2)
        self.assertEqual(c["pending"]["patch"], FIX)
        d = send(restored, "apply", c, patch=FIX)
        self.assertTrue(d["met"])
        self.assertEqual(d["remaining"]["attempts"], 1)
        self.assertIn("treeOptimum", send(restored, "report")["result"]["receipt"]["axioms"])

    def test_splits_are_charged_and_recovery_never_solves(self):
        spec = dict(policy(), request=plan(splits=1), permissions=dict(weights=["L"], split=[""]))
        h = self.host(spec)
        other = self.host(spec)
        old = send(other)
        action = dict(kind="split", path="", variable="y1", cut=0, method="dual")
        with patch(SOLVER, side_effect=[SPLIT["left"], SPLIT["right"]]) as spy:
            done = send(h, "apply", send(h), patch=action)
            self.assertEqual(spy.call_count, 2)
        self.assertTrue(done["met"])
        with patch(SOLVER, side_effect=AssertionError):
            stale = send(other, "apply", old, patch=action)
            self.assertEqual(stale["result"]["diagnostic"]["code"], "E_STALE")
            self.assertEqual(stale["head"], old["head"])
            restored = self.host(spec, expected=done["checkpoint"])
            again = send(restored)
            self.assertEqual(again["head"], done["head"])
            undo = send(restored, "undo", again)
            self.assertEqual(undo["remaining"], dict(attempts=2, splits=0))
            retry = send(restored, "apply", undo, patch=action)
            self.assertEqual(retry["result"]["diagnostic"]["path"], "/splits")
            self.assertEqual(retry["checkpoint"], undo["checkpoint"])
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("UPDATE events SET result='{}' WHERE seq=2")
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            self.host(spec)

    def test_weaker_certificate_preserves_active_bound(self):
        spec = dict(policy(), request=request(SPLIT, 12))
        h = BranchWorkspace(RAW, dict(weights=BASE["weights"]), spec, self.path)
        a = send(h)
        self.assertEqual(a["bound"]["value"], 13)
        self.assertFalse(a["met"])
        b = send(h, "apply", a, patch=dict(FIX, weights=[0, 0]))
        self.assertEqual(b["result"]["diagnostic"]["code"], "E_REGRESSION")
        self.assertEqual(b["head"], a["head"])
        self.assertEqual(b["remaining"]["attempts"], 2)
        self.assertEqual(send(h, "check", b)["result"]["proof"], dict(cold_match=True))

    def test_failed_attempt_cannot_refund_split(self):
        h = self.host()
        a = send(h)
        edit = dict(kind="split", path="L", variable="y0", cut=2, method="provided", left=[0, 0], right=[True, 0])
        b = send(h, "apply", a, patch=edit)
        self.assertEqual(b["head"], a["head"])
        self.assertEqual(b["result"]["diagnostic"]["path"], "/patch/right/0")
        self.assertEqual(b["remaining"], dict(attempts=2, splits=0))
        self.assertEqual([e["kind"] for e in b["obligations"][0]["allowed"]], ["weights"])
        restored = self.host(expected=b["checkpoint"])
        self.assertEqual(send(restored)["remaining"], b["remaining"])
        self.assertEqual(send(restored, "apply", send(restored), patch=edit)["status"], "rejected")

    @skipUnless(os.getenv("ORPROOF_P0033"), "set ORPROOF_P0033 for the registered instance")
    def test_p0033_fixed_lower_goal(self):
        args = ["--p0033", os.environ["ORPROOF_P0033"], "--state", self.path,
                "--policy", PILOT.with_name("p0033-policy.json"), "--proposal", PILOT.with_name("p0033-map.json")]
        first = PILOT.with_name("p0033-review.jsonl").read_text().splitlines()[0]
        weights = json.loads(first)["request"]["actions"][0]["right"]
        with connect(args) as agent:
            steps = run(agent, weights)
        self.assertEqual([s["bound"]["value"] for s in steps], [2521, 2521, 2551, 2551, 2521])
        self.assertTrue(all(s["goal"]["value"] == 2600 and not s["met"] for s in steps))
        self.assertEqual(steps[2]["gap"], 538)
