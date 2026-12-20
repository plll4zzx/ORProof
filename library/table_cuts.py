"""Reviewed adapter for a row-major table and its recovery loop."""
import re

from formal.structured import need
from library import table_program

REF = "recover_head@1"
THEOREM = "ORProof.TableCut.valid"
MODULE = "ORProof.TableCut"
PREMISES = ("structured_binding", "initialized", "preserved")
CONCLUSION = "reachable_facts"
SOURCES = (*table_program.SOURCES, "../library/table_cuts.py", "ORProof/Head.lean",
           "ORProof/TableCut.lean", "ORProof/KnapsackLoop.lean", "ORProof/TableLoop.lean",
           "ORProof/Knapsack.lean", "ORProof/Indexed.lean", "ORProof/Loop.lean")
AUDITED = table_program.NAMES
NAMES = [*AUDITED, "ORProof.Structured.Head.invariant", "ORProof.Structured.Head.exit",
         "ORProof.TableProgram.recoverStep", "ORProof.TableCut.initialized", "ORProof.TableCut.invariant",
         "ORProof.TableCut.reachesExit", "ORProof.TableCut.expose", "ORProof.TableCut.project",
         THEOREM, "ORProof.TableCut.take", "ORProof.TableCut.finish",
         "Extracted.recovery", "Extracted.project", "Extracted.exits"]

# Bind both sides of the cut to the extracted blocks, including the loop guard.
BRIDGE = """
namespace Extracted
open ORProof ORProof.Indexed ORProof.Structured ORProof.Knapsack
open ORProof.TableProgram (Frame)
noncomputable section
local infixr:60 " ;;ₛ " => ORProof.Structured.seq

def atHead (n W : Nat) (w : Vec) (v : Values) :=
  let init := pc0 n W w v ;;ₛ pc1 n W w v ;;ₛ pc2 n W w v ;;ₛ pc3 n W w v ;;ₛ pc4 n W w v ;;ₛ
    pc5 n W w v ;;ₛ pc14 n W w v ;;ₛ pc15 n W w v ;;ₛ pc16 n W w v ;;ₛ pc17 n W w v
  Head (fun s => init {} = some s) (fun s => 0 < s.j)
    (pc19 n W w v ;;ₛ pc20 n W w v ;;ₛ pc21 n W w v ;;ₛ pc23 n W w v)

theorem recovery : pc18 = TableProgram.pc18 := by rfl

variable (n W : Nat) (w : Vec) (v : Values)

theorem project (s : Frame) (h : atHead n W w v s) :
    TableCut.Reached n W (fun i => v i.toNat) (fun i => w i.toNat)
      (fun i => s.table i.toNat) (fun i => s.chosen i.toNat) s.j s.used :=
  TableCut.project (n := n) (W := W) (w := w) (v := v) (s := s) h

theorem exits : ∃ s, atHead n W w v s ∧ ¬ 0 < s.j := TableCut.reachesExit n W w v

end
end Extracted
set_option linter.unusedVariables false
"""

PROOFS = {
    "preserve": """  refine ⟨by omega, by omega, ?_⟩
  exact ORProof.TableCut.take facts (by omega) (by omega) (by assumption)""",
    "assertion": "  exact ORProof.TableCut.finish facts (by omega) (by omega) (by omega)",
}


def header(program):
    code = table_program.structured(program)
    blocks = program.procedures[0].blocks
    edges = {5:(6,14), 7:(8,13), 10:(11,12), 12:(7,-1), 13:(5,-1),
             18:(19,24), 21:(22,23), 23:(18,-1), 27:(-1,-1)}
    need(len(blocks) == 28 and all((b.next, b.alternate) == edges.get(i, (i+1, -1))
                                   for i, b in enumerate(blocks)), "/blocks", "table control flow")
    return "import ORProof.TableCut\n" + table_program.render(code) + BRIDGE


def propose(kind, heads):
    if 18 not in heads or kind not in PROOFS:
        return None
    env = heads[18]
    slots = ("n", "capacity", "v", "w", "@1", "@6", "@7", "@8")
    args = [getattr(env.get(slot), "binder", env.get(slot)) for slot in slots]
    need(all(isinstance(a, str) and re.fullmatch(r"v[0-9]+", a) for a in args)
         and len(set(args)) == len(args), "/head", "distinct entry symbols")
    premise = "ORProof.TableCut.Reached " + " ".join(args)
    proof = "by\n  have facts := " + THEOREM + " head (by omega) (by omega)\n" + PROOFS[kind]
    return premise, proof
