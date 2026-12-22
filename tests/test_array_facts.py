"""Infer guarded writes through nested loops, and reject unearned read-back facts."""
import json
from unittest import TestCase

from checks import m2_ledger as ledger, trace
from core.math import Diagnostic, load
from core.program import run
from formal import kernel
from formal.local_proofs import LocalSession, environment
from frontends import task
from tests.test_local_proofs import ROOT, example


# The graph of strict precedence on a finite ordered set. No procedures,
# weights or capacity-dependent indexing. Use the host only as a typed harness.
ORDER = """program v1

algorithm StrictOrder() implements host
  state arcs = fill(n * n, 0)
  state row = 0
  while row < n invariant row <= n decreases n - row
    state col = 0
    while col < n invariant col <= n decreases n - col
      if row < col
        update arcs[row * n + col] = 7
      update col = col + 1
    update row = row + 1
  state a = 0
  while a < n invariant a <= n decreases n - a
    state b = 0
    while b < n invariant b <= n decreases n - b
      if arcs[a * n + b] == 7
        assert a < b
      update b = b + 1
    update a = a + 1
  state resultBits = fill(n, 0)
  return x = resultBits
"""


def compile_text(text=ORDER, data=None):
    manifest = example("pack")
    manifest["editable"] = []
    docs = {key:task.source(ROOT,key,ref) for key,ref in manifest["imports"].items()}
    docs["program"] = text
    manifest["imports"]["program"] = dict(path="order.orp", sha256=kernel.digest(text))
    if data is not None:
        docs["instance"] = json.dumps(data)
        manifest["imports"]["instance"]["sha256"] = kernel.digest(docs["instance"])
    return task.compile_task(None,manifest,documents=docs)


class ArrayFacts(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = environment(kernel.build(kernel.ROOT))

    def test_strict_order_read_after_two_nested_scans(self):
        current = compile_text()
        ordinary = LocalSession().check(current,self.env)
        self.assertEqual([n["kind"] for n in ordinary["goals"] if n["status"]=="open"], ["assertion"])
        work = []
        prover = LocalSession(work=work,array_facts=True)
        good = prover.check(current,self.env)
        self.assertEqual((good["status"],good["family"],good["coverage"]), ("local_only","open","open"))
        record = good["array_facts"]
        self.assertEqual(record["status"], "proved")
        fact, = record["candidates"]
        self.assertEqual((fact["marker"],fact["predicate"]), (7,"(gr < gc)"))
        self.assertTrue(all("ORProof.GridFacts.Marked" in g["proposition"] for g in good["goals"]
                            if g["kind"] in ("init","preserve","assertion")))
        target, = [g for g in good["goals"] if g["kind"]=="assertion"]
        for site in (fact["write"],fact["guard"]):
            self.assertIn(site+"#step",target["uses"])
        self.assertEqual(good,prover.check(current,self.env))
        self.assertFalse(work[-1]["rechecked"])
        self.assertEqual(good,LocalSession(cold=True,array_facts=True).check(current,self.env))
        for n in range(6):
            case = compile_text(data=dict(n=n,capacity=0,w=[1]*n,v=[1]*n))
            self.assertEqual(run(case.revision.program,case.analysis,case.instance)["status"],"execution_checked")

    def test_failed_hypothesis_never_authorizes_a_read_or_a_cache_hit(self):
        bad = ORDER.replace("      update col", "      else\n        update arcs[row * n + col] = 7\n      update col")
        for change, reason in ((bad, "preserve"),(ORDER.replace("n * n, 0","n * n, 7"),"init"),
                               (ORDER.replace("row < col","row <= col"),"assertion"),
                               (ORDER.replace("a * n + b","b * n + a"),"assertion")):
            with self.subTest(reason=reason):
                current = compile_text(change)
                work = []
                prover = LocalSession(work=work,array_facts=True)
                report = prover.check(current,self.env)
                self.assertEqual(report["status"],"open")
                self.assertEqual(report["array_facts"]["status"],"rejected")
                self.assertTrue(any("#"+reason+"@" in site for site in report["array_facts"]["failed"]))
                leaf, = [g for g in report["goals"] if g["kind"]=="assertion"]
                self.assertNotIn("Marked",leaf["proposition"])
                self.assertEqual(leaf["status"],"open")
                self.assertEqual(set(prover.cache),{g["key"] for g in report["goals"] if g["status"]=="proved"})
                self.assertTrue(work[-1]["discarded"]["modules"])
                if reason=="preserve":
                    self.assertEqual(report,prover.check(current,self.env))
                    self.assertFalse(work[-1]["discarded"]["reused"])
                    self.assertIn(leaf["site"],work[-1]["rechecked"])
                actual = run(current.revision.program,current.analysis,current.instance)
                self.assertEqual(actual["diagnostic"]["code"],"E_ASSERT")

    def test_read_without_a_matching_store_stays_open(self):
        current = compile_text(ORDER.replace("row * n + col","col + row * n"))
        result = LocalSession(array_facts=True).check(current,self.env)
        self.assertEqual(result["array_facts"]["status"], "no_match")
        self.assertEqual(result["status"], "open")

    def test_grid_has_no_alias_only_for_in_range_columns(self):
        kernel.lake(kernel.ROOT, "build", "ORProof.GridFacts").check_returncode()
        src = """import ORProof.GridFacts
open ORProof.GridFacts
theorem overlap : (0 : Int) * 4 + 4 = 1 * 4 + 0 := by decide
theorem cannotCross (i j : Int) (lo : 0 ≤ j) (hi : j < 4)
    (eq : i * 4 + j = 1 * 4 + 0) : i = 1 ∧ j = 0 :=
  coordinates lo hi (by decide) (by decide) eq
"""
        names = ["ORProof.GridFacts."+n for n in ("initial","coordinates","write","clear","read")]
        names += ["overlap","cannotCross"]
        src += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
        status,_,log = kernel.audited_module(kernel.ROOT,src,names)
        self.assertEqual(status,"accepted",log[-800:])

    def test_rolling_proofs_are_local_even_when_column_order_is_wrong(self):
        path = ROOT / "examples/p7/rolling"
        base = task.compile_task(ROOT,load(path/"five-task.json"))
        altered = base.revise(load(path/"five-forward.json")[0])
        work = []
        prover = LocalSession(work=work,array_facts=True)
        for step in (base,altered):
            report = prover.check(step,self.env)
            self.assertEqual((report["proved"],report["pending"],report["family"]),(27,0,"open"))
            self.assertEqual(report["array_facts"]["status"],"proved")
            leaf, = [g for g in report["goals"] if g["site"]=="/body/8#preserve@4F.17T.19T"]
            self.assertEqual(leaf["status"],"proved")
            self.assertIn("ORProof.GridFacts.Marked",leaf["proposition"])
        self.assertEqual(len(work[1]["reused"]),26)
        self.assertEqual(work[1]["rechecked"],["/procedures/0/body/0#exit_contract@"])
        self.assertEqual(LocalSession(cold=True,array_facts=True).check(altered,self.env),report)

    def test_mode_requires_an_actual_proof(self):
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            task.execute(ROOT,example("pack"),[],array_facts=True)

    def test_registered_proof_checks_both_local_counts_and_family_failure(self):
        registry = load(ledger.REGISTRY)
        case = registry["cases"]["family_graph"]
        for pin in (None, "receipt"):
            self.assertIn("--array-facts",ledger.command(case,"source","report",pin))
        result = dict(case["expected"])
        result["failed_declarations"] = [[],result.pop("failed_declarations.1")]
        self.assertTrue(ledger.matches(result,case["expected"]))
        for edit in (dict(local_pending=[0,1]),dict(local_proved=[26,27]),
                     dict(array_facts=["proved","rejected"]),dict(typed_family=["proved","proved"])):
            self.assertFalse(ledger.matches(dict(result,**edit),case["expected"]))
        del result["local_proved"]
        self.assertFalse(ledger.matches(result,case["expected"]))
        case["array_facts"] = False
        with self.assertRaises(trace.Invalid):
            ledger.validate(registry,*( (ROOT/"docs"/doc).read_text(encoding="utf8")
                                        for doc in ("implementation-plan.md","requirements.md")))
