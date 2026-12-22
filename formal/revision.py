"""Instance-only Lean evidence with independent source checks for integer vectors."""
from copy import deepcopy
from fractions import Fraction
from math import lcm

from core.analysis import compare
from core.math import Diagnostic, canonical, identity
from core.problem.domain import decision_domain
from core.revision import require
from formal import kernel, vector_claims, vector_task
from formal.analysis import Encoder, _literal


def apply_lemma(current, encoder, optimum, lines, names):
    """Take only reviewed adapter names, never Lean text from the catalog."""
    goal = current.analysis.guarantee
    minimize = current.instance.problem.direction == "minimize"
    if goal.kind == "optimal":
        rule, theorem = "close", "ORProof.Optimization.close"
        premises, conclusion = ("extremum", "returned_feasible", "attains"), "optimal"
    elif minimize:
        rule, theorem = "ratio_of_lower", "ORProof.ratio_of_lower"
        premises, conclusion = ("lower_bound", "local_ratio"), "minimum_ratio"
    else:
        rule, theorem = "ratio_of_upper", "ORProof.ratio_of_upper"
        premises, conclusion = ("upper_bound", "local_ratio"), "maximum_ratio"
    ref = current.id
    match = current.catalog.bind_lemma(rule+"@1", "finite_exit", theorem, [[p, ref] for p in premises],
                                       [conclusion, ref], {"$g": ref})
    # A signature match can also describe a withdrawn theorem. Recheck before
    # rendering, including on a hit in the verifier's local declaration cache.
    require(match["status"] == "requires_replay" and not match["blockers"],
            "E_WITHDRAWN", "/imports/library", "active exit lemma", match["entry"])
    require(match["source"] == "formal/ORProof/Optimization.lean" and
            (match["entry"], match["revision"]) in current.library_refs and
            all(current.catalog.signatures[p] == ("InstanceGoal",) for p in (*premises, conclusion)),
            "E_BINDING", "/imports/library", "compiled instance theorem and source", match["entry"])
    if goal.kind == "optimal":
        # Encode the complete Cartesian box, including a zero-dimensional decision.
        domain, point = "Unit", "()"
        for binder, witness in reversed(list(zip(encoder.binders, encoder.witness))):
            domain = binder.split(" : ", 1)[1][:-1]+" × "+domain
            point = f"({witness}, {point})"
        args = " ".join("x"+".2"*i+".1" for i in range(len(encoder.binders)))
        order = "a ≤ b" if minimize else "b ≤ a"
        lines.extend([
            f"def model : ORProof.Optimization Unit ({domain}) Int :=",
            f"  ⟨fun _ => True, fun _ x => feasible {args} = true, fun _ x => cost {args}, fun a b => {order}⟩",
            f"theorem liftedExit : model.Optimal () {point} := by",
            f"  apply {theorem} model (b := ({optimum} : Int))",
            f"  · exact fun x h => extremum {args} h",
            "  · exact returnedPoint.1",
            "  · exact verifiedExit"])
    else:
        num, den = goal.amount.numerator, goal.amount.denominator
        cost = "(cost "+" ".join(encoder.witness)+").toNat"
        lhs, rhs = (cost, str(optimum)) if minimize else (str(optimum), cost)
        side = "lower" if minimize else "upper"
        lines.extend([
            f"theorem liftedExit : {den} * {lhs} ≤ {num} * {rhs} := by",
            f"  apply {theorem} ({side} := benchmark.toNat)",
            "  all_goals decide +kernel"])
    names.extend([theorem, "liftedExit"])
    return dict(entry=match["entry"], revision=match["revision"], theorem=theorem)


def render(current, execution, *, comparison=None):
    task, instance = current.analysis, current.instance
    model, goal = instance.problem, task.guarantee
    require(len(task.contract.guarantees) == 1 and goal.kind in ("ratio", "optimal"),
            "E_CAPABILITY", "/contract", "one ratio or optimal goal", goal.kind)
    require(execution.get("status") in ("execution_checked", "counterexample") and
            execution.get("output", {}).get("kind") == "solution",
            "E_EVIDENCE", "/execution", "complete solution", execution.get("status"))
    point = execution["output"]["point"]
    ev = instance.evaluate(point)
    if comparison is None:
        comparison = compare(task, instance, limit=256)
    require(ev.feasible and comparison.status == "instance_checked", "E_SCOPE", "/decision",
            "feasible point and valid finite benchmark (at most 256 assignments)", comparison.status)
    encoder = Encoder(instance, point)
    checks = [encoder.emit(t) for t in (*model.assumptions, *model.constraints)]
    obj = encoder.emit(model.objective)
    base = encoder.emit(goal.bound) if goal.bound is not None else _literal(comparison.optimum)
    optimum, benchmark, value = map(Fraction, (comparison.optimum, comparison.benchmark, ev.objective))
    unit = lcm(base.denominator, obj.denominator, optimum.denominator, benchmark.denominator, value.denominator)
    best, ref, claimed = (int(x * unit) for x in (optimum, benchmark, value))
    minimize = model.direction == "minimize"
    binders = " ".join(encoder.binders)
    args = " ".join(f"x{i}" for i in range(len(encoder.binders)))
    witness = " ".join(encoder.witness)
    universal = f"∀ {binders}, " if binders else ""
    cost = f"(cost {args})"
    dominates = f"({best}) ≤ {cost}" if minimize else f"{cost} ≤ ({best})"
    reference = f"({ref} : Int) ≤ ({best})" if minimize else f"({best} : Int) ≤ ({ref})"
    lines = ["import ORProof.Optimization", "import Std", "set_option maxHeartbeats 4000000",
             f"def feasible {binders} : Bool := " + (" && ".join(checks) or "true"),
             f"def cost {binders} : Int := {obj.scaled(unit)}",
             f"def benchmark : Int := {base.scaled(unit)}"]
    names = []

    def prove(name, statement):
        names.append(name)
        lines.append(f"theorem {name} : {statement} := by decide +kernel")

    # The denotation is independently evaluated on the host for each point.
    # Do not infer agreement merely from equal optimum values.
    _, points = decision_domain(instance, 256)
    for i, candidate in enumerate(points):
        result = instance.evaluate(candidate)
        terms = " ".join(Encoder(instance, candidate).witness)
        expected = Fraction(result.objective) * unit
        require(expected.denominator == 1, "E_EXACT", "/objective", "integer after scaling", str(expected))
        prove(f"point{i}", f"feasible {terms} = {str(result.feasible).lower()} ∧ cost {terms} = ({int(expected)})")

    optimum_point = " ".join(Encoder(instance, dict(comparison.witness)).witness)
    prove("attained", f"feasible {optimum_point} = true ∧ cost {optimum_point} = ({best})")
    prove("extremum", f"{universal}feasible {args} = true → {dominates}")
    prove("referenceValid", f"benchmark = ({ref}) ∧ {reference}")
    prove("returnedPoint", f"feasible {witness} = true ∧ cost {witness} = ({claimed})")
    actual = f"(cost {witness})"
    if goal.kind == "optimal":
        statement = f"{actual} = ({best})"
        met = claimed == best
    else:
        prove("nonnegative", f"{universal}feasible {args} = true → 0 ≤ {cost}")
        prove("nonnegativeReference", "0 ≤ benchmark")
        left, right = (actual, "benchmark") if minimize else ("benchmark", actual)
        a, b = (claimed, ref) if minimize else (ref, claimed)
        met = a <= goal.amount * b
        statement = f"{goal.amount.denominator} * {left} ≤ {goal.amount.numerator} * {right}"
    require(met == (execution["status"] == "execution_checked"), "E_EVIDENCE", "/exit",
            "contract and independent comparison agree", "different")
    prove("verifiedExit" if met else "violatedExit", statement if met else f"¬ ({statement})")
    lemma = apply_lemma(current, encoder, best, lines, names) if met else None
    source_check = None
    if vector_task.applies(current):
        source_check = vector_task.attach(current, lines, names, encoder, point, comparison,
                                          claimed, best, ref, met, unit)
    lines.extend("run_cmd ORProof.audit \u0060"+name for name in names)
    return "\n".join(lines)+"\n", names, dict(
        status="proved" if met else "refuted", scope="instance_decision", direction=model.direction,
        objective=canonical(value), optimum=canonical(optimum), benchmark=canonical(benchmark),
        point=point, checked_points=comparison.total, unit=unit, lemma=lemma, source_check=source_check)


def decision_module(current, execution):
    """Build the submission and host obligations together, before any cache lookup or audit."""
    if not vector_task.applies(current) or execution.get("output", {}).get("kind") != "solution":
        return render(current, execution)
    comparison = compare(current.analysis, current.instance, limit=256)
    claim = vector_claims.prepare(current, execution, comparison)
    code, names, result = render(current, execution, comparison=comparison)
    code, names = vector_claims.bind(claim, code, names, result)
    return code, names, result


def verifier(*, cold=False, work=None, trace_text=None, include_local=True, array_facts=False):
    """Only certificates produced in this verification pass can be reused."""
    from formal.local_proofs import LocalSession, environment
    paths = LocalSession(cold=cold, work=work, array_facts=array_facts)
    session = None if cold else {}

    def verify(current, execution):
        # Keep the usual decision theorem for complete solutions unless a
        # trace was requested. A pause has no such theorem to fall back to.
        if (current.analysis.contract.stop=="bounded" and not current.projection and
                (trace_text is not None or execution.get("output",{}).get("kind")!="solution") and
                any(b.op=="frontier" for p in current.revision.program.procedures for b in p.blocks)):
            from formal.queue_proof import certify
            version = kernel.build(kernel.ROOT)
            queue = certify(current,execution,trace_text)
            result = dict(status="proved", scope="instance_search_exit", family="open",
                          task=current.task_ref, revision=current.id, contract=current.analysis.contract.id,
                          instance=current.instance.id, subject=queue["subject"],
                          reference=current.analysis.reference_id, direction=queue["direction"],
                          toolchain=version, module=queue["module"], execution="bounded_queue_replay",
                          translation="trusted_cfg_and_regions", point=queue["incumbent"],
                          objective=queue["objective"], conclusion=queue["conclusion"], bounds=queue["bounds"],
                          optimality="proved" if queue["exit"]=="solution" else "open",
                          publication="withheld", queue=queue)
            if include_local:
                result["local"] = paths.check(current,environment(version))
            return dict(result,id=identity("orproof.instance-exit.v1", result))

        try:
            code, names, result = decision_module(current, execution)
        except (IndexError, KeyError, AttributeError, TypeError, NotImplementedError) as exc:
            raise Diagnostic("E_CAPABILITY", "/proof", "supported finite terms", type(exc).__name__) from exc
        # Ephemeral, producer-local cache. No imported report can populate this.
        version = kernel.build(kernel.ROOT)
        env = environment(version)
        key = (current.task_ref, current.instance.id, current.analysis.id, code, tuple(names),
               identity("verification-environment.v1", [env, result["source_check"]]))
        if session is not None and key in session and kernel.valid_audit(names, session[key]):
            axioms = deepcopy(session[key])
        else:
            if result["source_check"]:
                build = kernel.lake(kernel.ROOT, "build", "ORProof.VectorTask")
                if build.returncode:
                    raise RuntimeError(build.stdout[-1200:])
            status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
            if status != "accepted":
                raise Diagnostic("E_KERNEL", "/proof", "instance declarations and audit", log[-1500:])
        if any(b.op=="frontier" for p in current.revision.program.procedures for b in p.blocks):
            from formal.box_trace import check as check_regions
            result["regions"] = check_regions(current,execution,result["unit"])
        if trace_text is not None:
            from library.pack_trace import check
            result["structured_trace"] = check(current, execution, trace_text)
        if include_local and not current.projection:
            result["local"] = paths.check(current, env)
        result.update(task=current.task_ref, revision=current.id, contract=current.analysis.contract.id,
                      instance=current.instance.id, subject=current.revision.program.bind(current.analysis).id,
                      reference=current.analysis.reference_id, module=kernel.digest(code), toolchain=version,
                      axioms=axioms, family="open", execution="trusted_interpreter",
                      translation="lean_vector_instance" if result["source_check"] else "trusted")
        receipt = dict(result, id=identity("orproof.instance-exit.v1", result))
        # A failed region, trace or local check must not seed the next revision.
        if session is not None and result["status"] == "proved":
            session[key] = deepcopy(axioms)
        return receipt

    return verify
