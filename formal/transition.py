"""Emit inclusion, separating points and transfer claims over the two source tasks."""
from core.semantics import require


def _point(values):
    require(type(values) is list and all(type(x) is int for x in values),
            "/transition/point", "integer coordinates", "invalid")
    return f"({values} : Point)"


def declarations(report, best):
    parts = []
    names = ["ORProof.Transition."+name for name in
             ("includeBox", "outsideBox", "passBound", "passEmpty", "recheck")]
    for key, name, a, b in (("lost", "oldToNew", "sourceOld", "sourceNow"),
                            ("gained", "newToOld", "sourceNow", "sourceOld")):
        names.append(name)
        if report[key] is None:
            parts.append(f"""
theorem {name} : Transition.Included {a} {b} :=
  Transition.includeBox _ _ (by decide +kernel) (by decide +kernel)
""")
        else:
            p = _point(report[key])
            parts.append(f"""
theorem {name} : Transition.Outside {a} {b} {p} :=
  Transition.outsideBox _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
""")
    old = report["recheck"]
    if old is not None:
        names.append("checkedPrior")
        p, original = _point(old["point"]), _point(best["point"])
        b, v = old["old_value"], old["new_value"]
        require(type(v) is int and type(b) is int and type(old["feasible"]) is bool,
                "/transition", "scores and feasibility", "invalid")
        ok = "true" if old["feasible"] else "false"
        parts.append(f"""
theorem checkedPrior : {p} = {original} ∧ Claim sourceOld {p} ({b} : Int) ∧
    ((problem sourceNow).feasible () {p} ↔ {ok} = true) ∧ cost sourceNow {p} = ({v} : Int) :=
  ⟨by decide +kernel, originalOld, Transition.recheck _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
""")
    retained = report["retained"]
    if retained is not None:
        names.append("retained")
        if retained["kind"] == "infeasible":
            parts.append("""
theorem retained : Impossible sourceNow :=
  Transition.passEmpty _ _ originalOld newToOld (by decide +kernel)
""")
        else:
            direction = {"lower":"minimize", "upper":"maximize"}[retained["kind"]]
            value = retained["value"]
            require(type(value) is int, "/transition", "integer bound", "invalid")
            parts.append(f"""
theorem retained : sourceNow.direction = "{direction}" ∧
    sourceNow.unit = sourceOld.unit ∧ Transition.Preserved sourceNow ({value} : Int) :=
  ⟨by decide +kernel, Transition.passBound _ _ _ _ originalOld newToOld
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
""")
    return "".join(parts), names
