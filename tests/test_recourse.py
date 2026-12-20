"""Staged feasibility, independent policy enumeration and attempted future reads."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import product
import json
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from core.recourse import _emit, _solve, plan
from formal.semantics import certify
from frontends.semantics import main

D = Path(__file__).resolve().parents[1]/"examples/semantics"
MODEL, SIGNALS, SCHEDULE, PROGRAM = [D/f"inventory-{k}.json"
                                   for k in ("model","signals","commitments","selector")]
RAW, INFO, DOC, PROG = [p.read_bytes() for p in (MODEL,SIGNALS,SCHEDULE,PROGRAM)]


def encode(obj):
    return json.dumps(obj,separators=(",",":")).encode()


def schedule(stages=(0,1,2), **patches):
    data = json.loads(DOC)
    for slot, stage in zip(data["variables"],stages):
        slot["stage"] = stage
    return encode(dict(data,**patches))


def peek():
    # Reads signal 2 before any observations. Both branches return stock = 1.
    p = json.loads(PROG)
    p["selectors"][0]["branches"] = [dict(guards=[1], value=1)]
    return encode(p)


class RecourseTests(TestCase):
    def test_inventory_synthesis_and_cli_submission(self):
        report = certify(RAW,information=INFO,commitments=DOC)
        self.assertTrue({"Semantics","Information","Recourse"}.issubset(report["libraries"]))
        self.assertEqual(report["status"],"instance_infeasible")
        self.assertEqual(report["information"]["earliest"],2)
        result = report["recourse"]
        self.assertEqual(result["origin"],"synthesized")
        self.assertEqual(result["program"],json.loads(PROG))
        self.assertEqual(result["static_reads"],2)
        self.assertEqual(result["offline"],dict(domain_points=8,row_evaluations=128,feasible_pairs=6))
        self.assertEqual(result["search"],dict(rounds=3,projections=12))
        self.assertEqual(result["release"],"withheld")
        for events, (a,b) in zip(result["events"],product(range(2),repeat=2)):
            self.assertEqual([e["reads"] for e in events],[[],[1],[2]])
            self.assertEqual([e["value"] for e in events],[1,a,b])
        for name in ("permissionsNow","meteredNow","allowedNow","causalNow","eventsNow","recourseNow"):
            self.assertIn(name,report["axioms"])
        with redirect_stdout(StringIO()) as output:
            code = main([str(MODEL),"--information",str(SIGNALS),
                         "--commitments",str(SCHEDULE),"--program",str(PROGRAM)])
        self.assertEqual(code,0,output.getvalue())
        other = json.loads(output.getvalue())
        self.assertEqual(other["recourse"]["events"],result["events"])
        self.assertNotEqual(other["id"],report["id"])
        self.assertEqual(other["recourse"]["origin"],"submitted")
        self.assertNotIn("search",other["recourse"])

    def test_fixed_dependency_of_archived_mip_is_stable(self):
        root = D.parents[1]
        tree = json.loads((root/"examples/miplib/p0033-tree.json").read_bytes())
        for name,digest in tree["libraries"].items():
            source = (root/"formal/ORProof"/(name+".lean")).read_text(encoding="utf8")
            self.assertEqual(sha256(source.encode()).hexdigest(),digest,name)
        self.assertFalse({"Information","Recourse"}.intersection(tree["libraries"]))

    def test_early_commitment_rules_out_every_policy(self):
        result = certify(RAW,information=INFO,commitments=schedule((0,0,2)))
        self.assertEqual(result["recourse"]["status"],"infeasible")
        self.assertIsNone(result["recourse"]["program"])
        self.assertIn("ORProof.Recourse.impossible",result["axioms"])
        self.assertNotIn("eventsNow",result["axioms"])

    def test_reject_future_even_when_unused_or_output_unchanged(self):
        p = json.loads(PROG)
        order = p["selectors"][1]["branches"]
        p["probes"].append(dict(signal=1,equals="low"))
        order.extend([dict(guards=[2],value=0),dict(guards=[1],value=0)])
        with patch("formal.semantics.kernel.build") as backend:
            for program in (peek(),encode(p)):
                with self.assertRaisesRegex(Diagnostic,"E_FUTURE"):
                    certify(RAW,information=INFO,commitments=schedule(max_reads=8),program=program)
            backend.assert_not_called()
        forged = json.loads(peek())
        with self.assertRaisesRegex(Diagnostic,"E_FUTURE"):
            _emit(forged["probes"],forged["selectors"][0],())

    def test_invalid_capabilities_and_unbound_programs(self):
        with self.assertRaisesRegex(Diagnostic,"/program"):
            certify(RAW,information=INFO,program=PROG)
        with self.assertRaisesRegex(Diagnostic,"/commitments"):
            certify(RAW,commitments=DOC)
        with self.assertRaisesRegex(Diagnostic,"/commitments"):
            certify(RAW,information=INFO,commitments=DOC,policy=b"[]")
        for field in ("cache","oracle","preprocess","scenario","stage"):
            p = json.loads(PROG)
            p["selectors"][0][field] = "untrusted"
            with self.subTest(field=field), self.assertRaises(Diagnostic):
                plan(RAW,INFO,DOC,encode(p))
        for idx in (False,-1,2):
            p = json.loads(PROG)
            p["selectors"][1]["branches"][0]["guards"] = [idx]
            with self.assertRaises(Diagnostic):
                plan(RAW,INFO,DOC,encode(p))

    def test_authority_and_budget_not_chosen_by_program(self):
        for doc in (schedule((True,1,2)),schedule((0,1,3)),schedule(max_reads=True),
                    schedule(information_sha256="0"*64),schedule(variables=[])):
            with self.assertRaises(Diagnostic):
                plan(RAW,INFO,doc,PROG)
        with self.assertRaisesRegex(Diagnostic,"information_sha256"):
            plan(RAW,INFO+b" ",DOC,PROG)
        for candidate in (None,PROG):
            with self.assertRaisesRegex(Diagnostic,"E_BUDGET"):
                plan(RAW,INFO,schedule(max_reads=1),candidate)
        changed = json.loads(PROG)
        changed["selectors"][0]["fallback"] = 0
        with self.assertRaisesRegex(Diagnostic,"violation"):
            plan(RAW,INFO,DOC,encode(changed))

    def test_lean_rejects_hidden_future_read(self):
        doc = schedule(max_reads=3)
        poisoned = plan(RAW,INFO,doc,PROG)
        poisoned.update(program=json.loads(peek()), program_sha256=sha256(peek()).hexdigest(), static_reads=3)
        for row in poisoned["events"]:
            row[0]["reads"] = [2]
        with patch("formal.semantics.plan",return_value=poisoned):
            with self.assertRaisesRegex(Diagnostic,"E_KERNEL"):
                certify(RAW,information=INFO,commitments=doc,program=peek())

    def test_lean_rechecks_trace_and_infeasibility(self):
        trace = plan(RAW,INFO,DOC)
        trace["events"][1][1]["reads"] = []
        false = plan(RAW,INFO,DOC)
        false.update(program=None,status="infeasible")
        for tamper in (trace,false):
            with self.subTest(status=tamper["status"]), patch("formal.semantics.plan",return_value=tamper):
                with self.assertRaisesRegex(Diagnostic,"E_KERNEL"):
                    certify(RAW,information=INFO,commitments=DOC)

    def test_replay_binds_schedule_even_with_same_actions(self):
        prior = certify(RAW,information=INFO,commitments=DOC,program=PROG)
        with self.assertRaisesRegex(Diagnostic,"/replay"):
            certify(RAW,information=INFO,commitments=schedule(max_reads=3),program=PROG,replay=prior)

    def test_against_exhaustive_binary_policies(self):
        # Enumerate all triples of arbitrary feasible subsets, including empty and
        # nonconvex ones. The oracle sees complete actions, never solver projections.
        histories = ["aa","ab","ba"]
        rows = [dict(history=list(h)) for h in histories]
        points = list(product((0,1),repeat=2))
        sets = [{p for i,p in enumerate(points) if mask & (1 << i)} for mask in range(16)]
        for stages in product(range(3),repeat=2):
            legal = [a for a in product(points,repeat=3)
                     if all(a[i][j]==a[k][j] or histories[i][:s]!=histories[k][:s]
                            for i,k in ((0,1),(0,2),(1,2)) for j,s in enumerate(stages))]
            for pools in product(sets,repeat=3):
                answer,_,_ = _solve(rows,stages,pools)
                if answer is None:
                    self.assertFalse(any(a in pools[0] and b in pools[1] and c in pools[2] for a,b,c in legal))
                else:
                    self.assertIn(tuple(answer),legal)
                    self.assertTrue(all(p in pool for p,pool in zip(answer,pools)))
