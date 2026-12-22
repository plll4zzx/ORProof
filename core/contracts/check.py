"""Recompute finite instance facts. No solver status or claimed proof is trusted."""
from core.math import Diagnostic, SEMANTICS, canonical, fields, scalar
from core.problem.domain import decision_domain
from core.search import verify_cover
from core.search import neighborhood
from core.search.proofs import SCHEMA as REGION_PROOF, replay as replay_regions
from core.transforms import CERT as TRANSFORM_PROOF, replay as replay_transform
from .spec import choice, point_key


def _distance(left, right):
    total = 0
    for (_, a), (_, b) in zip(left, right):
        total += sum(x != y for x, y in zip(a, b)) if isinstance(a, tuple) else int(a != b)
    return total


def _witness(key):
    return {k: canonical(v) for k, v in key}


def violation(guarantee, direction, cost, benchmark):
    """Signed excess in the original objective direction, with no division by a benchmark."""
    lhs, rhs = (cost, benchmark) if direction == "minimize" else (benchmark, cost)
    if guarantee.kind == "ratio":
        return lhs - guarantee.amount * rhs
    if guarantee.kind == "additive":
        return lhs - rhs - guarantee.amount
    if guarantee.kind in ("optimal", "nonworse"):
        return lhs - rhs
    raise Diagnostic("E_GUARANTEE", "/kind", "scalar quality comparison", guarantee.kind)


def _radius_one(g):
    return g.kind == "local" and g.reference == "hamming" and g.amount == 1


def _quality(instance, key, cost, feasible, best, guarantee, path, *, local=None, limit=100000):
    kind = guarantee.kind
    minimize = instance.problem.direction == "minimize"
    sign = 1 if minimize else -1
    ref = guarantee.reference
    result = dict(path=path, kind=kind, status="proved")

    def fail(reason, **detail):
        return {**result, "status": "refuted", "reason": reason, **detail}

    if kind == "feasible":
        return result
    if kind == "local":
        if guarantee.neighborhood is not None or (local is not None and _radius_one(guarantee)):
            center, moves = _witness(key), guarantee.neighborhood
            if moves is None:
                moves = neighborhood.HammingOne.bind(instance)
                result["hamming"] = 1
            if local is None:
                local = neighborhood.scan(instance, center, moves, limit=limit)
            proof = neighborhood.verify(instance, center, moves, local, limit=limit)
            result.update(neighborhood=proof["scope"], checked=proof["checked"])
            if proof["improving"]:
                row = proof["improving"][0]
                return fail("improving_neighbor", point=moves.apply(center, row["action"]),
                            objective=row["objective"], action=row["action"])
            return result
        result["hamming"] = guarantee.amount
        for point, value in feasible:
            if sign * value < sign * cost and _distance(point, key) <= guarantee.amount:
                return fail("improving_neighbor", point=_witness(point), objective=canonical(value))
        return result
    if kind == "nonworse":
        point = dict(guarantee.baselines)[instance.id]
        benchmark = instance.evaluate(dict(point)).objective
        result.update(version=ref, benchmark=canonical(benchmark))
        return result if sign * cost <= sign * benchmark else fail("baseline_better", point=_witness(point))
    opt_point, optimum = best
    if kind == "optimal":
        if cost != optimum:
            return fail("better_solution", point=_witness(opt_point), objective=canonical(optimum))
        return result
    base = optimum
    result.update(reference=ref, amount=canonical(guarantee.amount))
    if guarantee.bound is not None:
        base = guarantee.bound.evaluate(dict(instance.parameters))
        if sign * base > sign * optimum:
            return dict(result, status="blocked", reason="invalid_bound", bound=canonical(base),
                        point=_witness(opt_point), objective=canonical(optimum))
    result["value"] = canonical(base)
    if kind == "ratio":
        negative = next(((p, v) for p, v in feasible if v < 0), None)
        if negative or base < 0:
            point, value = negative or (opt_point, optimum)
            return dict(result, status="blocked", reason="nonnegative_domain_required",
                        point=_witness(point), objective=canonical(value))
    if violation(guarantee, instance.problem.direction, cost, base) > 0:
        return fail("quality", actual=canonical(cost), optimum=canonical(optimum))
    return result


def _partial(instance, output, feasible, best, sign):
    """A point frontier must still contain every feasible improvement."""
    fields(output, "/exit", ("kind", "incumbent", "lower", "upper", "frontier"))
    point = output["incumbent"]
    incumbent = None
    if point is not None:
        key = point_key(instance, point, "/exit/incumbent")
        result = instance.evaluate(dict(key))
        if not result.feasible:
            raise Diagnostic("E_FEASIBLE", "/exit/incumbent", "feasible", point)
        incumbent = result.objective
    dual, primal = ("lower", "upper") if sign == 1 else ("upper", "lower")
    value = scalar("Rat", output[dual], "/exit/" + dual)
    if best is not None and sign * value > sign * best[1]:
        raise Diagnostic("E_BOUND", "/exit/" + dual, "valid dual bound", canonical(value))
    claim = output[primal]
    if claim is not None:
        claim = scalar("Rat", claim, "/exit/" + primal)
    if claim != incumbent:
        raise Diagnostic("E_BOUND", "/exit/" + primal, canonical(incumbent), canonical(claim))
    frontier = output["frontier"]
    if type(frontier) is not list or not frontier:
        raise Diagnostic("E_FRONTIER", "/exit/frontier", "nonempty point list", frontier)
    keys = {point_key(instance, p, f"/exit/frontier/{i}") for i, p in enumerate(frontier)}
    for key, cost in feasible:
        if (incumbent is None or sign * cost < sign * incumbent) and key not in keys:
            raise Diagnostic("E_COVERAGE", "/exit/frontier", "cover every improvement", _witness(key))
    return dict(status="partial_checked", conclusion="feasible" if point is not None else "unknown",
                bounds={dual: canonical(value), primal: canonical(incumbent)}, frontier_size=len(keys),
                quality="open")


def _closed_solution(report, instance, contract, key, cost):
    goals = [_quality(instance, key, cost, (), (key, cost), g, f"/contract/guarantees/{i}")
             for i, g in enumerate(contract.guarantees)]
    status = next((s for s in ("refuted", "blocked") if any(g["status"] == s for g in goals)), "exit_checked")
    return dict(report, status=status, conclusion="optimal", point=_witness(key),
                objective=canonical(cost), goals=goals)


def check_exit(contract, instance, output, *, limit=100000):
    """An instance exit check never proves action coverage, termination or a family theorem."""
    contract.require_instance(instance)
    if type(output) is not dict or "kind" not in output:
        raise Diagnostic("E_EXIT", "/exit", "tagged exit", output)
    allowed = {"decision": ("solution", "infeasible"), "solution": ("solution",),
               "bounded": ("solution", "infeasible", "partial")}[contract.stop]
    kind = choice(output["kind"], allowed, "/exit/kind")
    sign = 1 if instance.problem.direction == "minimize" else -1
    report = dict(semantics=SEMANTICS, contract=contract.id, problem=instance.problem.id,
                  instance=instance.id, direction=instance.problem.direction, scope="instance_exit",
                  execution="open", actions=contract.actions, step_budget=contract.steps,
                  conclusion="unknown", checked_points=0, exit=kind)
    cert = output.get("certificate")
    local = None
    certified_ball = False
    if type(cert) is dict and cert.get("schema") == neighborhood.SCHEMA:
        named = sum(g.neighborhood is not None for g in contract.guarantees)
        certified_ball = len(contract.guarantees) == 1 and _radius_one(contract.guarantees[0])
        if kind != "solution" or not (named == 1 or certified_ball):
            raise Diagnostic("E_SCOPE", "/exit/certificate", "one matching neighborhood goal", kind)
        fields(output, "/exit", ("kind", "point", "certificate"))
        local = cert
        output = dict(kind=kind, point=output["point"])
        report.update(coverage="neighborhood", trust="python_exact")
    elif type(cert) is dict and cert.get("schema") in (REGION_PROOF, TRANSFORM_PROOF):
        if kind == "partial":
            raise Diagnostic("E_FRONTIER", "/exit", "resumable frontier required", kind)
        fields(output, "/exit", ("kind", "certificate", "point") if kind == "solution" else ("kind", "certificate"))
        expected = "optimal" if kind == "solution" else "infeasible"
        if cert["schema"] == TRANSFORM_PROOF:
            checked = replay_transform(instance, cert, goal=expected, limit=limit)
            proof = checked["result"]
            report.update(coverage="transform_chain", bounds=proof["bounds"], certificate=checked["certificate_id"],
                          trust=checked["trust"], transfer_checks=proof["checks"])
        else:
            proof = replay_regions(instance, cert)
            if not proof["complete"] or proof["conclusion"] != expected:
                raise Diagnostic("E_COVERAGE", "/exit/certificate", expected, proof["conclusion"])
            report.update(coverage="region_proof", bounds=proof["bounds"], certificate=proof["certificate_id"],
                          trust=proof["trust"], checked_points=sum(t["rule"] == "point" for t in proof["trace"]))
        if kind == "infeasible":
            return dict(report, status="exit_checked", conclusion="infeasible")
        key = point_key(instance, output["point"], "/exit/point")
        if key != point_key(instance, proof["point"], "/certificate/point"):
            raise Diagnostic("E_EXIT", "/exit/point", proof["point"], output["point"])
        cost = instance.evaluate(dict(key)).objective
        if all(g.kind in ("optimal", "feasible", "nonworse", "additive") for g in contract.guarantees):
            return _closed_solution(report, instance, contract, key, cost)
        output = dict(kind="solution", point=proof["point"])
    elif "certificate" in output:
        ledger = verify_cover(instance, output)
        report.update(coverage="box_cover", bounds=ledger.bounds(), frontier_size=len(ledger.pending),
                      transitions=len(ledger.events),
                      checked_points=sum(row["op"] == "visit" for row in ledger.events))
        if kind == "partial":
            conclusion = "unknown" if ledger.point is None else "optimal" if ledger.closed() else "feasible"
            return dict(report, status="partial_checked", conclusion=conclusion,
                        incumbent=ledger.point, quality="open")
        if kind == "infeasible":
            return dict(report, status="exit_checked", conclusion="infeasible")
        # A closed cover proves optimality. Some other conclusions still need witnesses
        # about the entire feasible domain (e.g. nonnegative costs for a ratio).
        if all(g.kind in ("optimal", "feasible", "nonworse", "additive") for g in contract.guarantees):
            key = point_key(instance, ledger.point, "/exit/point")
            return _closed_solution(report, instance, contract, key, ledger.best)
        output = dict(kind="solution", point=ledger.point)
    if kind == "solution":
        fields(output, "/exit", ("kind", "point"))
        key = point_key(instance, output["point"], "/exit/point")
        evaluation = instance.evaluate(dict(key))
        if not evaluation.feasible:
            return dict(report, status="refuted", path="/exit/point", reason="infeasible_point",
                        failed=[t.path for t, ok in zip(instance.problem.constraints, evaluation.constraints)
                                if not ok])
        report.update(conclusion="feasible", objective=canonical(evaluation.objective), point=_witness(key))
    elif kind == "infeasible":
        fields(output, "/exit", ("kind",))
    feasible, best = [], None
    needs_domain = any(g.kind not in ("feasible", "nonworse") and g.neighborhood is None
                       for g in contract.guarantees)
    if kind != "solution" or (needs_domain and not certified_ball):
        domain = decision_domain(instance, limit)
        if domain is None:
            return dict(report, status="unknown", reason="enumeration_limit", limit=limit)
        report["checked_points"], points = domain
        for point in points:
            result = instance.evaluate(point)
            if result.feasible:
                feasible.append((tuple(point.items()), result.objective))
        best = min(feasible, key=lambda item: sign * item[1], default=None)
    if kind == "infeasible":
        if best is not None:
            return dict(report, status="refuted", conclusion="feasible", reason="feasible_witness",
                        point=_witness(best[0]))
        return dict(report, status="exit_checked", conclusion="infeasible")
    if kind == "partial":
        return {**report, **_partial(instance, output, feasible, best, sign)}
    if best is not None and best[1] == evaluation.objective:
        report["conclusion"] = "optimal"
    goals = [_quality(instance, key, evaluation.objective, feasible, best, g, f"/contract/guarantees/{i}",
                      local=local if certified_ball or g.neighborhood is not None else None, limit=limit)
             for i, g in enumerate(contract.guarantees)]
    status = next((s for s in ("refuted", "blocked") if any(g["status"] == s for g in goals)),
                  "exit_checked")
    return dict(report, status=status, goals=goals)
