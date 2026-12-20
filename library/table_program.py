"""Bind a structured-program theorem to a typed table implementation."""
import json
import subprocess

from core.math import Diagnostic, Vector, elaborate
from formal.kernel import ROOT, audited_module, check_module, digest, lake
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

SOURCES = ("ORProof/SourceWitness.lean", "ORProof/TableSource.lean", "ORProof/Structured.lean",
           "ORProof/TableProgram.lean", "ORProof/TableCorrect.lean",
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


def check_translation(program, *, source_text=None):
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
        status, axioms, log = audited_module(ROOT, source, NAMES, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(result, reason="backend_unavailable", detail=str(exc))
    if status != "accepted":
        return dict(result, reason="unproved", kernel_status=status, log=log)
    if source_text is not None:
        result["source_check"] = _check_source(code, source_text)
    return dict(result, status="proved", theorem="Extracted.optimal", axioms=axioms)


SOURCE_NAMES = ["ORProof.SourceWitness.Grammar.unique", "ORProof.SourceWitness.Grammar.ambiguous",
                "ORProof.TableSource.corresponds", "ORProof.TableSource.recognized",
                "ORProof.TableSource.rejected", "FromText.reads", "FromText.link", "FromText.optimal"]


def _names(text):
    """An untrusted proposal. Lean checks the spelling, binding and denotation."""
    from frontends.program_text import parse

    parsed = parse(text)[0]
    slots, binders = [], []

    def collect(body):
        for stmt in body:
            if stmt[0] in ("state", "let"):
                slots.append(stmt[1])
            elif stmt[0] == "while":
                collect(stmt[4])
            elif stmt[0] == "if":
                collect(stmt[2])
                collect(stmt[3])
            elif stmt[0] == "assert":
                cond = stmt[1]
                if isinstance(cond, list) and cond[0] == "==" and isinstance(cond[1], list):
                    expr = cond[1]
                    if len(expr) == 4 and expr[0] == "sum":
                        binders.append(expr[1])

    collect(parsed["body"])
    need(len(slots) == len(LAYOUT) and len(binders) == 1, "/source", "table declarations")
    return [parsed["name"], *slots, *binders]


def _printable(text):
    return type(text) is str and all(c == "\n" or " " <= c <= "~" for c in text)


def render_source(code, text, names):
    """No identifiers or source fragments are interpolated as Lean syntax."""
    need(_printable(text) and len(names) == 13 and all(_printable(s) for s in names),
         "/source", "printable ASCII with LF")
    return "import ORProof.TableSource\n" + render(code) + """
namespace FromText
open ORProof ORProof.TableSource
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def submitted : String := """ + json.dumps(text) + """
def names : Names := ⟨""" + ", ".join(map(json.dumps, names)) + """⟩

theorem reads : Reads submitted names := by
  exact ⟨rfl, rfl, rfl⟩

theorem link : interpret submitted names = some Extracted.program := by
  rw [Extracted.agreement]
  exact recognized reads

theorem optimal : ∃ p, interpret submitted names = some p ∧ TableProgram.Solves p :=
  ⟨_, link, Extracted.optimal⟩

end FromText
""" + "".join(f"run_cmd ORProof.audit `{name}\n" for name in SOURCE_NAMES)


def _check_source(code, text):
    record = dict(status="open", scope="canonical_table_source", source_sha256=digest(text),
                  runtime_refinement="open", external_binding="utf8_lf")
    try:
        need(len(text) <= 4096 and _printable(text), "/source", "canonical source up to 4096 characters")
        source = render_source(code, text, _names(text))
    except (Diagnostic, RecursionError, ValueError):
        return dict(record, reason="unsupported_source")
    record.update(target_sha256=digest(source))
    try:
        built = lake(ROOT, "build", "ORProof.TableSource")
        if built.returncode:
            raise RuntimeError(built.stdout)
        status, axioms, _ = audited_module(ROOT, source, NAMES + SOURCE_NAMES, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired):
        return dict(record, reason="backend_unavailable")
    if status != "accepted":
        return dict(record, reason="source_unproved", kernel_status=status)
    return dict(record, status="proved", theorem="FromText.optimal", target_source=source, axioms=axioms)


FILE_CHECK = """
/- Place the independently supplied UTF-8/LF program beside this file. -/
namespace FileCheck
open ORProof ORProof.TableSource
def original : String := include_str "submitted.orp"
theorem same : original = FromText.submitted := by rfl
theorem optimal : ∃ p, interpret original FromText.names = some p ∧ TableProgram.Solves p := by
  rw [same]
  exact FromText.optimal
end FileCheck
run_cmd ORProof.audit `FileCheck.same
run_cmd ORProof.audit `FileCheck.optimal
"""


def export_source_proof(path, result):
    """Export only a fresh successful result from the local verifier."""
    need(path.suffix == ".lean", "/export", "new .lean file")
    row = result.get("structured_program", {}).get("source_check", {})
    need(result["status"] == "optima_checked" and row.get("status") == "proved",
         "/export", "successful source proof")
    with path.open("xb") as handle:
        handle.write((row["target_source"] + FILE_CHECK).encode("utf8"))
