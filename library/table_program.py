"""Bind a structured-program theorem to a typed table implementation."""
import subprocess

from core.math import Diagnostic, Vector, elaborate
from formal.kernel import ROOT, check_module, digest, lake
from formal.structured import emit, need

INPUTS = {"n": ("n", "Nat", None), "capacity": ("W", "Nat", None),
          "w": ("w", Vector("n","Nat"), "n"), "v": ("v", Vector("n","Int"), "n")}
EXTENT = elaborate(["*", ["+","n",1], ["+","capacity",1]],
                   {key: kind for key, (_,kind,_) in INPUTS.items()})
LAYOUT = [
    ("stride", "Nat", False), ("table", Vector("expr:"+EXTENT.id, "Int"), True),
    ("i", "Nat", True), ("c", "Nat", True), ("prior", "Nat", False), ("cell", "Int", True),
    ("chosen", Vector("n","Nat"), True), ("j", "Int", True), ("used", "Nat", True),
    ("k", "Int", False), ("room", "Int", False)]


def structured(program):
    need(len(program.procedures) == 1, "/procedures", "one pure algorithm")
    return emit(program.procedures[0], INPUTS, LAYOUT, "x")

SOURCES = ("ORProof/Structured.lean", "ORProof/TableProgram.lean", "ORProof/TableCorrect.lean",
           "structured.py", "../library/table_program.py", "../core/program/lower.py",
           "../core/program/runtime.py", "../frontends/program_text.py")
NAMES = ["ORProof.Structured.total", "ORProof.TableProgram.columns", "ORProof.TableProgram.rowsDone",
         "ORProof.TableProgram.recoverDone", "ORProof.TableProgram.correct",
         "Extracted.agreement", "Extracted.optimal"]


def render(code):
    return """import ORProof.TableCorrect
import ORProof.Audit
namespace Extracted
open ORProof ORProof.Indexed ORProof.Structured ORProof.Knapsack
open ORProof.TableProgram (Frame)
noncomputable section
set_option linter.unusedVariables false
local infixr:60 " ;;ₛ " => ORProof.Structured.seq

""" + code + """

theorem agreement : program = ORProof.TableProgram.program := by rfl
theorem optimal : ORProof.TableProgram.Solves program := by
  rw [agreement]
  exact ORProof.TableProgram.correct

end
end Extracted
""" + "".join(f"run_cmd ORProof.audit `{name}\n" for name in NAMES)


def check_translation(program):
    """Called after the instance model and kernel version have been checked."""
    result = dict(status="open", program=program.id, scope="structured_semantics",
                  extraction="trusted_python", runtime_refinement="open",
                  excluded=["phase_cost", "resource_limits", "interpreter", "source_parser"])
    try:
        code = structured(program)
    except Diagnostic as exc:
        return dict(result, reason="unsupported", diagnostic=exc.record())
    source = render(code)
    result.update(target_source=source, target_sha256=digest(source), blocks=len(program.procedures[0].blocks))
    try:
        built = lake(ROOT, "build", "ORProof.TableCorrect")
        if built.returncode:
            raise RuntimeError(built.stdout)
        status, axioms, log = check_module(ROOT, source, NAMES)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(result, reason="backend_unavailable", detail=str(exc))
    if status != "accepted":
        return dict(result, reason="unproved", kernel_status=status, log=log)
    return dict(result, status="proved", theorem="Extracted.optimal", axioms=axioms)
