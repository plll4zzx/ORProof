"""One fixed controller for paired experiments on instance ratio goals."""
from core.knowledge import Catalog
from core.math import Diagnostic
from .gap import Study, _search

MODES = ("original", "parameter", "structure")
CONTROLS = ("full", "no_lookup", "no_reuse", "no_strengthening")
MAP_CONTROLS = ("full", "no_reformulation")


def _grid(last):
    # One signed parameter. Zero is the identity on the host's [0,last].
    half = (last+1)//2
    for k in sorted({-last, -half, half, last} - {0}):
        yield k, [["let", "picked", ["min", ["max", "index", max(k, 0)], last+min(k, 0)]]]


def propose(spec, mode, control, catalog):
    if mode not in MODES or control not in CONTROLS:
        raise Diagnostic("E_EXPERIMENT", "/arm", [MODES, CONTROLS], [mode, control])
    study = Study(spec)
    actions, choices, lookups = [], [dict(method="original")], []

    def enqueue(action, method, **details):
        actions.append(action)
        choices.append(dict(method=method, **details))

    menu = study.actions()
    strengthen = control != "no_strengthening"
    if strengthen:
        for a in menu:
            if a["kind"] == "provide_proof":
                enqueue(a, "extend_bound")
    plain = next((a for a in menu if a["kind"] == "change_program"), None)
    last = study.ctor["extent"]-1
    if plain and mode != "original":
        for k, body in _grid(last):
            enqueue(dict(plain, body=body), "clamp", k=k)
    if mode == "structure":
        if plain:
            # A structural move available even without library access.
            step = [["state", "picked", "index"],
                    ["if", ["<", "index", last], [["update", [["picked", ["+", "index", 1]]]]], []]]
            enqueue(dict(plain, body=step), "successor")
        if control != "no_lookup":
            g = study.parent
            facts = [["bounded_constructor", g]]
            if "change_program" in study.allow:
                facts.append(["editable_selection", g])
            goal = ["cost_target", g]
            hits = Catalog(catalog).search(facts, goal)
            lookups.append(dict(facts=facts, goal=goal, matches=hits))
            for hit in hits:
                if hit["status"] == "proposal_only" and hit["generator"] == "project_cost_and_scan":
                    for a in menu:
                        if a["kind"] == "change_program" or (strengthen and a["kind"] == "joint"):
                            enqueue(a, "project_cost_and_scan", entry=hit["entry"], revision=hit["revision"])
    return dict(choices=choices, actions=actions, lookups=lookups)


def generate(spec, mode, control, catalog, rules, observe=None, *, compare_maps=False, phase=None):
    if compare_maps and control not in MAP_CONTROLS:
        raise Diagnostic("E_EXPERIMENT", "/control", MAP_CONTROLS, control)
    plan = propose(spec, mode, "full" if compare_maps else control, catalog)
    trace = _search(spec, actions=plan["actions"], budget=rules,
                    reuse=control != "no_reuse", observe=observe,
                    reformulate=compare_maps and control == "full", phase=phase)
    return plan, trace


def outcomes(plan, trace):
    """Read only a freshly certified trace. Count programs separately from proofs."""
    proof = trace["proof"]
    rows = []
    if len(plan["choices"]) != len(trace["routes"]):
        raise Diagnostic("E_EXPERIMENT", "/routes", "one route per choice", len(trace["routes"]))
    for choice, route in zip(plan["choices"], trace["routes"]):
        cert = proof["comparisons"].get(route["name"])
        node = trace["graph"]["nodes"]["apply/"+route["program"]]
        run = node["evidence"]
        approved = bool(cert and cert["claim"] == "ratio")
        rows.append(dict(name=route["name"], choice=choice, approved=approved, proof=cert,
                         status=route["status"], program=run.get("revision", {}).get("id"),
                         steps=run.get("execution", {}).get("counts", {}).get("steps"),
                         cost=run.get("value"), saved_cost=route["saved_cost"],
                         raised_lower=route["raised_lower"]))
    passed = [r for r in rows if r["approved"]]
    best = min(passed, key=lambda r: (r["cost"], r["steps"], r["name"]), default=None)
    kinds = [trace["graph"]["proposals"][key]["combine_rule"] for key in proof["leaves"]]
    lowers = kinds.count("relax_and_lift")+kinds.count("affine_relax_and_lift")
    return dict(rows=rows, best=best, programs=len({r["program"] for r in passed}),
                certificates=len(passed), lower_proofs=lowers, upper_proofs=len(kinds)-lowers,
                declarations=len(proof["axioms"]), work=trace["work"])
