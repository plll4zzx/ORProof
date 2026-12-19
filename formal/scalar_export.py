"""Executable Lean specialization of the scalar-loop encoding."""
from .loops import _expr, _shape, verify as verify


def implementation(program, task):
    view, head = _shape(program, task)
    proc = view.procedure
    body = proc.blocks[head+1:-1]
    env = {d.name: f"p.i{j}" for j, d in enumerate(task.contract.problem.params)}
    env.update({slot: f"s.v{j}" for j, (slot, _, _) in enumerate(proc.layout)})
    if len(body) == 2:
        slot, extent, _, score, _ = body[0].args
        env[slot] = "a"
        weight = _expr(score, env)
        domain = f"(List.range {extent.value}).map Int.ofNat"
        cover = """intro s a ha
    simp only [machine] at ha
    apply List.mem_map.mpr
    exact ⟨a.toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg ha.1⟩"""
        observable = "xs"
    else:
        weight, domain, observable = "0", "[0]", "[]"
        cover = "intro s a ha; simp only [machine] at ha; simp [ha]"
    return f"""open ORProof.Refinement

def policy (p : Inputs) : Driver (machine p) where
  guard := by intro s; simp only [machine]; infer_instance
  legal := by intro s a; simp only [machine]; infer_instance
  domain := {domain}
  cover := by
    {cover}
  score s a := {weight}

def exported (p : Inputs) :=
  drive (policy p) (rank p (initial p) + 1) (initial p)

def observeRun (p : Inputs) : Option (List (List Int)) := do
  let (xs, r) ← exported p
  pure [{observable}, [Int.ofNat (xs.length + 1)], [r]]

theorem checkedExport (p : Inputs) (h : validInput p) :
    ∃ xs r, exported p = some (xs, r) ∧ Follows (policy p) (initial p) xs r ∧
      xs.length + 1 ≤ rank p (initial p) + 1 ∧ post p r := by
  exact transfer (policy p) _ _ _ (checkedLoop p h)
"""


def observe(task, instance):
    values = dict(instance.parameters)
    inputs = ", ".join(str(values[d.name]) for d in task.contract.problem.params)
    return f"observeRun ⟨{inputs}⟩"
