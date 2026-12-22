"""Program keys, original graph constraints, all legal actions and exact menu charges."""
import json
import re
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import explore, run
from core.wire import REPORT
from formal import family_goal, family_graph, kernel
from formal.expected import literal
from formal.stack_paths import Encode
from frontends.task import compile_task
from tests.cover_oracle import covers, graphs, matching
from tests.p7.unweighted import D, ROOT, bits, inputs
from tests.p7.preferences import candidates
from tests.test_stack_paths import recursive

PROFILE = "CoverFamily.json"
PIN = "6528e26fad4ea47c992fa799300146b6e04d6d5e70af68fbdf505bdb8f4d7128"
BLOCKED = "1dda209debade635ce2e127c55d49b08c69514533c91a7edc350b0e0457e39d1"
NS = "ORProof.CoverStack."
EMPTY = """program v1

algorithm Empty() implements host
  state i = 0
  choose i in range(capacity) where i < 0 prefer ceil_div(1, 0)
  else
    return x = i
  return x = 1
"""


def machine(enc, raw):
    ir = literal(REPORT.encode(enc.keys(), "/keys").decode())
    return f"""
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
def submitted : ORProof.StackMachine.Program := readStackMachine {ir} {literal(raw)}
theorem encoded : submitted = {enc.model()} := rfl
run_cmd ORProof.audit `encoded
"""


class CoverStack(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        cls.bundle = family_graph.package(PROFILE, PIN)
        cls.profile = cls.bundle[0]
        kernel.lake(kernel.ROOT, "build", *family_graph.MODULES, *cls.profile["modules"]).check_returncode()
        cls.base = compile_task(ROOT, load(D/"task.json"))
        cls.cut = cls.base.revise(load(D/"remove.json")[0])
        cls.variants = [cls.base]
        for change in load(D/"reprice.json"):
            cls.variants.append(cls.variants[-1].revise(change))

    def prove(self, src, names=None):
        names = names or re.findall(r"^run_cmd ORProof.audit `([.\w]+)", src, re.M)
        status, axioms, log = kernel.audited_module(kernel.ROOT, src, names)
        self.assertEqual(status, "accepted", log[:1500])
        self.assertEqual(set(axioms), set(names))
        return log

    def test_repricing_keeps_all_actions_but_changes_actual_work(self):
        charges = ["1,0", "1,0", "4,0", "1 + g.m * 28,g.m * 9"]
        inputs_checked = [
            ([0,2], 4, 127, 20), ([2,0], 4, 127, 20),
            ([1], 2, 87, 13), ([1], 2, 330, 94),
        ]
        obligations = set()
        for c, (_, original), cost, expected in zip(self.variants, candidates(), charges, inputs_checked, strict=True):
            with self.subTest(program=c.revision.program.id):
                self.assertEqual(c.revision.program.id, original.program.id)
                family_graph.context(self.profile, c.index())
                e = run(c.revision.program, c.analysis, c.instance)
                self.assertEqual((e["actions"], e["exit"]["objective"], e["counts"]["reads"],
                                  e["counts"]["comparisons"]), expected)
                obligations.add(family_goal.description(c, branch=True)["obligation"])
                source = family_graph.generate(self.bundle, c, e) + """
namespace ORProof.CoverStack
theorem pricesCorrect (g : Matching.Graph) : (pricing g).val = ⟨""" + cost + """⟩ := by
  simp [pricing, AllActions.combine]
end ORProof.CoverStack
run_cmd ORProof.audit `ORProof.CoverStack.pricesCorrect
"""
                log = self.prove(source, self.profile["declarations"]+[NS+"pricesCorrect"])
                closure = family_graph.dependencies(self.profile, log)[NS+"sourceRatio"]
                for name in ("Matching.allChoices", "ORProof.AllActions.inspect",
                             "ORProof.AllActions.restrictChoice", NS+"layout", NS+"write", NS+"testHead"):
                    self.assertIn(name, closure)
                self.assertNotIn(NS+"checked", closure)
                self.assertEqual("ORProof.AllActions.ratedSum" in closure, "g.m" in cost)
        self.assertEqual(len(obligations), 4)
        with self.assertRaises(Diagnostic):
            self.variants[-1].revise(load(D/"remove.json")[0])

    def test_action_tree_against_independent_bitsets(self):
        for n, edges in graphs(4):
            instance = self.base.instance.problem.bind(inputs(n, edges))
            optimum = min(mask.bit_count() for mask in covers(n, edges))
            expected = sorted(matching(edges))
            for c in self.variants:
                tree = explore(c.revision.program, c.analysis, instance)
                self.assertEqual(tree["status"], "instance_checked")
                actual = sorted((tuple(r["actions"]), bits(r["exit"]["point"])) for r in tree["executions"])
                self.assertEqual(actual, expected)
                for _, mask in actual:
                    self.assertLessEqual(mask.bit_count(), 2*optimum)

    def test_removed_action_can_block_after_a_successful_iteration(self):
        original, cut = [run(c.revision.program, c.analysis, c.instance) for c in (self.base, self.cut)]
        self.assertEqual(original["actions"], cut["actions"])
        self.assertEqual(original["exit"]["point"], cut["exit"]["point"])
        src = family_graph.generate(self.bundle, self.cut, cut)
        status, axioms, log = kernel.audited_module(kernel.ROOT, src, self.profile["declarations"])
        self.assertNotEqual(status, "accepted")
        self.assertEqual({k for k,v in axioms.items() if "sorryAx" in v},
                         {NS+"layout", NS+"sourceRatio"}, log[-1200:])
        raw = inputs(4, ((0,1),(2,3)))
        instance = self.base.instance.problem.bind(raw)
        p = self.cut.revision.program
        bad = run(p, self.cut.analysis, instance)
        self.assertEqual((bad["actions"], bad["diagnostic"]["code"]), ([0], "E_NO_ACTION"))
        block = (family_graph.LIB/"StackBlocked.lean").read_text(encoding="utf8")
        self.assertEqual(kernel.digest(block), BLOCKED)
        self.prove("import ORProof.StackDecode\n"+block+
                   machine(Encode.from_program(p, instance), json.dumps(raw))+"""
namespace ORProof.AllActions
open StackMachine StackPaths

def initial : State := (start submitted).get (by decide +kernel)
theorem fails : stuck submitted [0,0,0,0,0,0] initial = true := by decide +kernel
theorem missingEdge : stuck submitted [0,0,0,2] initial = false := by decide +kernel
theorem noDepth : ¬ ∃ n, Closed submitted true n initial :=
  fun ⟨_,closed⟩ => notClosed fails closed

end ORProof.AllActions
run_cmd ORProof.audit `ORProof.AllActions.fails
run_cmd ORProof.audit `ORProof.AllActions.missingEdge
run_cmd ORProof.audit `ORProof.AllActions.noDepth
""")

    def test_empty_menu_never_scores_and_preserves_the_slot_on_fallback(self):
        enc, data, _, selected = recursive(EMPTY)
        self.assertTrue(selected["trace"][1]["fallback"])
        self.assertEqual(selected["output"]["point"], {"x":0})
        self.assertEqual(selected["status"], "counterexample")
        fragments = self.bundle[2]
        end = next(i for i,v in enumerate(self.profile["proof"]) if v["file"] == "StackMenu.lean")
        header = "".join("import "+m+"\n" for m in (*family_graph.MODULES, *self.profile["modules"]))
        self.prove(header+machine(enc, data)+"\n".join(fragments[:end+1])+"""
namespace ORProof.EmptyMenu
open StackMachine AllActions Segment

def code := submitted.procs[0]'(by decide)
def machine (n : Nat) : Program := ⟨[[↑n]],submitted.procs⟩
def head : Frame := {proc := 0,pc := 1,locals := [some [0]]}
def size := Term.load (.input 0)
def test := Term.bin .lt (.load (.slot 0)) (.num 0)
def price := Term.ceilDiv (.num 1) (.num 0)

theorem noEligible (n : Nat) :
    Scan (machine n) head 0 size test price n (fun _ => False) ⟨1,0⟩ ⟨1,1⟩ ⟨0,0⟩ := by
  refine ⟨by decide,fun _ => ⟨_,rfl,rfl,rfl⟩,?_,fun _ _ bad => False.elim bad⟩
  intro i _
  refine ⟨0,?_,by simp⟩
  intro w
  have eq : bit ((i : Int) < 0) = 0 := by simp [bit]
  rw [← eq]
  exact ⟨_,rfl,rfl,rfl⟩

theorem allSizes (n : Nat) :
    ∃ s, start (machine n) = some s ∧ Total (machine n) s (fun ys => ys = [[0]]) := by
  let blank : Frame := {proc := 0,pc := 0,locals := [none]}
  let init : State := {stack := [blank],account := {calls := [1]}}
  have step : Path (machine n) blank head [(0,0)] :=
    zero (proc := code) (bl := code.blocks[0]'(by decide)) (j := 0) ⟨rfl,rfl⟩ rfl (by decide)
  refine ⟨init,rfl,via step ?_ init rfl ⟨show 3 < 6 by decide,rfl⟩⟩
  refine fallback (proc := code) (bl := code.blocks[1]'(by decide)) ⟨rfl,rfl⟩ rfl
    (noEligible n) (fun _ _ x => x) ?_
  exact finish (proc := code) (bl := code.blocks[2]'(by decide)) (ys := [[0]])
    ⟨rfl,rfl⟩ (fun _ => ⟨_,rfl⟩) rfl

end ORProof.EmptyMenu
run_cmd ORProof.audit `ORProof.EmptyMenu.noEligible
run_cmd ORProof.audit `ORProof.EmptyMenu.allSizes
""")
