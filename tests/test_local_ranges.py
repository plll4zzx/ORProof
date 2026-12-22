"""Conditional proofs for input-sized choices, signed maxima and array updates."""
from copy import deepcopy
from unittest import TestCase

from core.math import Diagnostic
from formal import kernel
from formal.local_proofs import LocalSession, environment
from frontends.family_evidence import attach_local
from tests.test_loop_frames import helper


def actions(size, guard=True, cost=0, fallback=None):
    return helper([["state","x",0], ["choose","x",size,guard,cost,fallback]])


class LocalRanges(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = environment(kernel.build(kernel.ROOT))

    def check(self, current, expected):
        report = LocalSession(cold=True).check(current, self.env)
        self.assertIn(report["status"], ("local_only","open"))
        self.assertEqual(report["family"], "open")
        self.assertEqual([g["kind"] for g in report["goals"] if g["status"] == "open"], expected)
        return [g for g in report["goals"] if g["procedure"] == "Best"]

    def test_size_empty_fallback_and_guarded_score(self):
        # range(n) can be empty. Reading past the end is safe only if no
        # allowed candidate can reach the score.
        cost = ["at","w","n"]
        self.check(actions("n"), ["progress_or_fallback"])
        self.check(actions(["+","n",1]), [])
        self.check(actions(0, True, cost, [["assert",["==","x",0]]]), [])
        self.check(actions("n", False, cost, [["assert",["==","x",0]]]), [])
        self.check(actions("n", True, cost, []), ["score_domain"])
        self.check(actions(17, ["<","x","n"], ["at","v","x"], []), [])
        self.check(actions(17, True, ["at","v","x"], []), ["score_domain"])

    def test_extent_and_short_circuit_reads_have_distinct_obligations(self):
        bad = ["at","w","n"]
        rows = self.check(actions(bad, True, 0, []), ["extent_domain"])
        self.assertTrue(any(g["kind"] == "extent_domain" for g in rows))
        read = ["<",bad,1]
        self.check(actions("n", ["and",False,read], 0, []), [])
        self.check(actions("n", ["or",True,read], 0, []), [])
        self.check(actions("n", ["or",False,read], 0, []), ["guard_domain"])

    def test_maximum_reads_only_live_terms_including_outer_binders(self):
        bad = ["at","w","n"]
        def assertion(n, value, default):
            expr = ["maximum","j",n,value,default]
            return helper([["assert",["==",expr,expr]]])
        self.check(assertion(0,bad,4), [])
        self.check(assertion(1,3,bad), [])
        self.check(assertion("n",3,bad), ["assertion_domain"])
        self.check(assertion(1,bad,4), ["assertion_domain"])
        self.check(assertion("n",["sum","k","n",["at","w","j"]],4), [])
        self.check(assertion(["+","n",1],["sum","k",1,["at","w","j"]],4), ["assertion_domain"])

    def test_signed_maximum_stable_ties_and_unique_winner(self):
        kernel.lake(kernel.ROOT, "build", "ORProof.LocalRange").check_returncode()
        src = """import ORProof.LocalRange
open ORProof.LocalRange
theorem zeroCase : maximum 0 (fun _ => -9) 8 = 8 := by decide
theorem nonempty : maximum 3 (fun i => -5 - (i : Int)) 8 = -5 := by decide
theorem tie {i : Nat} (h : First 100 (fun k => 2 ≤ k) (fun _ => -1) i) : i = 2 := by
  apply unique h
  exact ⟨by decide,by decide,fun j _ hj => Or.inr ⟨rfl,hj⟩⟩
"""
        names = ["zeroCase", "nonempty", "tie", "ORProof.LocalRange.select", "ORProof.LocalRange.witness",
                 "ORProof.LocalRange.sumWrite", "ORProof.LocalRange.sumBound"]
        src += "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
        status, _, log = kernel.audited_module(kernel.ROOT, src, names)
        self.assertEqual(status, "accepted", log[:900])

    def test_unearned_or_relabelled_cache_hit_is_rejected(self):
        leaf = dict(site="p", key="k", status="proved")
        graph = dict(revision="r", goals={"g":dict(local=[leaf])})
        hit = dict(revision="r", cold=False, reused=["p"], rechecked=[])
        fresh = dict(hit, reused=[], rechecked=["p"])
        row = dict(revision="r")
        for bad in (hit, dict(fresh,cold=True), dict(fresh,revision="s"), dict(fresh,rechecked=[]),
                    dict(fresh,reused=["p"])):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                attach_local([dict(row)], [graph], [bad])
        stale = deepcopy(graph)
        stale["goals"]["g"]["local"][0]["key"] = "another"
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            attach_local([dict(row),dict(row)], [graph,stale], [fresh,hit])
