"""Retrieve a method before generating a split. This module has no proof authority."""
from pathlib import Path

from core.math import Diagnostic, identity, load, scalar
from core.method_runs import directory, lookup
from core.synthesis.branch_search import choose
from core.synthesis.face import select
from core.synthesis.route_search import methods_for

LIB = Path(__file__).resolve().parents[2]/"library"
METHOD, RULE, SPLIT = "forced_coordinate@1", "integer_exclusion@1", "integer_split@1"
THEOREM = "ORProof.FaceLink.integer_exclusion"


def catalog(withdrawn=()):
    return directory(load(LIB/"methods.json"), load(LIB/"branch_methods.json"), withdrawn=withdrawn)


def routes(index, model, leaf):
    """A goal is local to the mathematical feedback, independent of benchmark labels."""
    scope = identity("branch.leaf.goal", [model["direction"], model["objective"], model["rows"], leaf])
    facts = [["objective_direction", scope, model["direction"]]]
    bounds = leaf["intervals"]
    if len(bounds) == len(model["objective"]) and all(type(a) is type(b) is int and a <= b for a, b in bounds):
        facts.append(["integer_box", scope])
    weights = leaf.get("weights")
    if (type(weights) is list and len(weights) == len(model["rows"])
            and all(scalar("Rat", w, "/weights") >= 0 for w in weights)):
        facts.append(["row_prices", scope])
    if leaf["cuts"]:
        facts.append(["split_allowed", scope])
    if model["attempts"] > 1:
        facts.append(["search_budget", scope])
    return methods_for(index, facts, ["improve_integer_bound", scope, model["direction"]])


def query(index, model, leaf):
    """Preserve the registered forced-split comparison arm after open retrieval."""
    options = [r for r in routes(index, model, leaf) if r["generator"] == "forced_distance"]
    if len(options) != 1 or options[0]["entry"] != METHOD:
        raise Diagnostic("E_BINDING", "/catalog", "one registered comparison method", len(options))
    match = {key: options[0][key] for key in
             ("entry", "revision", "status", "matched", "outstanding", "blockers", "goal", "forward")}
    return dict(match, path=leaf["path"], current=leaf["current"], needed=leaf["needed"])


def _split(index, leaf, match, choice):
    edit, why = choice["edit"], choice["reason"]
    scope, j, k = match["goal"][1], edit["column"], edit["cut"]
    fixed = next(t["value"] for t in why["analysis"]["fixed"] if t["column"] == j)
    value = scalar("Rat", fixed, "/fixed")
    if not (j in leaf["cuts"] and k < value < k+1):
        raise Diagnostic("E_BINDING", "/edit", "authorized fractional split", edit)
    fraction = ["fraction_between", scope, j]
    algorithm = lookup(index, [["split_allowed", scope], fraction], ["split_at_floor", scope, j], SPLIT)
    if algorithm["status"] != "requires_replay":
        raise Diagnostic("E_BINDING", "/algorithm", "available split algorithm", algorithm)
    # The algebraic calculation is a candidate. The conditional coordinate is
    # intentionally left outstanding until the actual leaf proof has replayed.
    pending = lookup(index, [fraction], ["exclude_contact", scope, j], RULE)
    if pending["outstanding"] != [["conditional_coordinate", scope, j]]:
        raise Diagnostic("E_BINDING", "/lemma", "missing conditional coordinate", pending)
    lo, hi = leaf["intervals"][j]
    children = [dict(path=leaf["path"]+side, column=j, interval=interval, needed=leaf["needed"])
                for side, interval in (("L", [lo, k]), ("R", [k+1, hi]))]
    return dict(method=match, algorithm=algorithm, lemma=pending, fraction=fixed,
                edit=edit, subgoals=children, status="proposal_only")


def propose(index, model, history):
    """Run on the same anonymous observations as the registered controller."""
    matches = [query(index, model, leaf) for leaf in model["leaves"]]
    report = dict(queries=matches, proposal=None)
    if any(f[0] in ("integer_box", "row_prices") for m in matches for f in m["outstanding"]):
        return None, dict(report, route="missing_input")
    fallback = choose(model, "fractional", history)
    if not fallback or fallback.get("edit", {}).get("kind") != "split":
        return fallback, dict(report, route="repair_or_check")
    enabled = [leaf for leaf, m in zip(model["leaves"], matches) if m["status"] == "proposal_only"]
    if not enabled:
        return fallback, dict(report, route="method_unavailable")
    method = index.entries[METHOD]
    if (method.generator != "forced_distance" or set(method.dependencies) != {RULE, SPLIT}
            or index.entries[SPLIT].kind != "algorithm" or index.entries[SPLIT].generator != "split_at_floor"):
        raise Diagnostic("E_BINDING", "/catalog", "registered method and algorithm", method.ref)
    # Keep repairs, reserves and the registered ordering. An unavailable
    # method cannot inspect the equality system of an ineligible leaf.
    choice = select(dict(model, leaves=enabled), history)
    if not choice or "equality" not in choice["reason"]:
        return fallback, dict(report, route="no_usable_fraction")
    path = choice["edit"]["path"]
    leaf, match = next((l, m) for l, m in zip(model["leaves"], matches) if l["path"] == path)
    return choice, dict(report, route="forced_distance", proposal=_split(index, leaf, match, choice))


def theorem_binding(index, proposal):
    """Type-check the intended inference. Only the host may attach its Lean witness."""
    scope, j = proposal["lemma"]["goal"][1:]
    match = index.bind_lemma(RULE, "face_link", THEOREM,
                             [["conditional_coordinate", scope, j], ["fraction_between", scope, j]],
                             ["exclude_contact", scope, j], {"$g": scope, "$j": j})
    if match["status"] != "requires_replay":
        raise Diagnostic("E_BINDING", "/lemma", "active theorem version", match["status"])
    return match["revision"]
