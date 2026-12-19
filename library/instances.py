"""Trusted theorem adapters. A plan can remove evidence, never introduce a proof or code."""
from pathlib import Path

from core.knowledge import Catalog
from core.math import Diagnostic, fields, identity, load
from core.math.structure import declare_rule, declare_structure
from formal import capacity, structures
from library.allocation.data import snapshot
from library.capacity import Capacity

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "library/catalog.json"
METRIC = ROOT / "examples/structures"
RESERVE = "reserve_floor@1"
DIRECT = "direct_sum"
SHORTCUT = "three_leg_shortcut@1"


def _subset(values, path, options, *, required=False):
    if (type(values) is not list or (required and not values)
            or any(type(x) is not str or x not in options for x in values)
            or len(set(values)) != len(values)):
        raise Diagnostic("E_CHOICE", path, sorted(options), values)
    return values


def _premises(batch, name, evidence, withhold):
    options = {atom[0] for atom, _, _ in evidence}
    absent = set(_subset(withhold, "/goals/" + name + "/withhold", options))
    parents = []
    for atom, witness, status in evidence:
        if atom[0] in absent:
            status, witness = "missing", None
        elif status != "available":
            absent.add(atom[0])
        parents.append(batch.graph.add(f"fact/{name}/{atom[0]}", "premise",
                       dict(atom=atom, witness=witness), status))
    return parents, absent


def _binding(match):
    return {key: match[key] for key in ("entry", "revision", "theorem_ref", "substitution", "matched",
                                        "outstanding", "unbound", "blockers", "status")}


def _capacity(batch, name, spec, data):
    path = "/goals/" + name
    routes = _subset(spec["routes"], path + "/routes", (RESERVE, DIRECT), required=True)
    files = ["library/instances.py", "library/capacity.py", "formal/capacity.py"]
    if spec["kind"] == "production":
        context = Capacity.from_snapshot(snapshot(data, spec["case"]))
        files.extend(["library/allocation/data.py", "core/formulations.py"])
    else:
        context = Capacity.read(data)
    if type(spec["group"]) is not list:
        raise Diagnostic("E_GROUP", path + "/group", "request list", spec["group"])
    selection = context.select(spec["group"])
    group, resources = selection.group, selection.neighbors
    delivery, regular, complete = selection.facts()
    evidence = [
        (delivery, [(k, x) for k, x in context.requests if k in group], "available"),
        (regular, [(k, x) for k, x in context.regular if k in resources], "available"),
        (complete, [(k, js) for k, js in context.eligible if k in group], "available"),
    ]
    parents, absent = _premises(batch, name, evidence, spec["withhold"])
    claim = dict(atom=selection.goal(), input=context.subject, group=group, resources=resources,
                 quantifier="all_nonnegative_integer_assignments", assumptions=[delivery, regular, complete],
                 conclusion="conditional_on_full_delivery", reserve_lower=selection.floor)
    applications = []
    for route in routes:
        deps = list(parents)
        if route == RESERVE:
            match = selection.match(batch.catalog, absent=absent)
            binding = _binding(match)
            deps.append("entry/" + route)
        else:
            binding = dict(rule="linear_sum.v1", target="checkedReserve",
                           outstanding=[atom for atom, _, _ in evidence if atom[0] in absent])

        def render(direct=route == DIRECT):
            source, _ = capacity.render(selection, direct=direct)
            return source, ["checkedReserve"] if direct else ["reserveFloor", "checkedReserve"]

        applications.append(batch.application(f"apply/{name}/{route}", claim, binding, deps, render, files))
    batch.graph.resolve(name, claim, applications)


def _local_rules(spec, inputs, catalog):
    """Register typed theorem data only. No file names or executable strings are interpreted."""
    if type(spec) is not dict or len(spec) > 128 or any(type(k) is not str for k in spec):
        raise Diagnostic("E_RULES", "/rules", "up to 128 local rules", "invalid")
    rules = {}
    for ref, item in spec.items():
        path = "/rules/" + ref
        name, _, version = ref.partition("@")
        if not name.isidentifier() or not version.isdecimal():
            raise Diagnostic("E_NAME", path, "name@number", ref)
        fields(item, path, ("structure", "theorem"))
        if any(type(x) is not str or x not in inputs for x in item.values()):
            raise Diagnostic("E_INPUT", path, sorted(inputs), item)
        structure = declare_structure(inputs[item["structure"]])
        rule = declare_rule(structure, inputs[item["theorem"]])
        catalog["predicates"]["holds"] = ["Carrier", "Proposition"]
        premises = []
        for j in rule.required:
            predicate = "law_" + structure.laws[j][0]
            catalog["predicates"][predicate] = ["Carrier", "Structure"]
            premises.append([predicate, "$m", structure.id])
        catalog["entries"].append(dict(id=name, version=version, kind="lemma", binders={"$m": "Carrier"},
            premises=premises, conclusion=["holds", "$m", identity("law", rule.conclusion.key())],
            generator="structures.v1", theorem_ref=rule.id, source=item["theorem"],
            examples=[], counterexamples=[], dependencies=[]))
        rules[ref] = rule
    return rules


def _structure(batch, name, spec, data, rules):
    files = ["library/instances.py", "formal/structures.py", "core/math/structure.py", "core/math/terms.py"]
    builtin = spec["kind"] == "shortcut"
    if builtin:
        structure = declare_structure(load(METRIC / "distance.json"))
        rules = {SHORTCUT: declare_rule(structure, load(METRIC / "shortcut.json"))}
        if [structure.laws[j][0] for j in rules[SHORTCUT].required] != ["triangle"]:
            raise Diagnostic("E_BINDING", "/laws", "triangle", rules[SHORTCUT].required)
        files.extend(["examples/structures/distance.json", "examples/structures/shortcut.json"])
    routes = _subset(spec["routes"], f"/goals/{name}/routes", rules, required=True)
    first = rules[routes[0]]
    structure = first.structure
    instance = structure.bind(data)
    for ref in routes:
        other = rules[ref]
        if other.structure.id != structure.id or other.conclusion.key() != first.conclusion.key():
            raise Diagnostic("E_SCOPE", "/goals/" + name, "same structure and conclusion", ref)
    goal = (("shortcut", instance.id) if builtin else
            ("holds", instance.id, identity("law", first.conclusion.key())))
    claim = dict(atom=goal, input=instance.id, structure=structure.id,
                 quantifier="all_vertices", conclusion=first.conclusion.key())
    required = sorted({j for ref in routes for j in rules[ref].required})
    hidden = _subset(spec["withhold"], "/goals/" + name + "/withhold",
                     {structure.laws[j][0] for j in required})
    facts, nodes = {}, {}
    for j in required:
        key, law = structure.laws[j]
        fact = ("triangle", instance.id) if builtin else ("law_" + key, instance.id, structure.id)
        facts[j] = fact
        witness = dict(structure=structure.id, instance=instance.id, property=law.key())
        status = "available"
        if key in hidden:
            status, witness = "missing", None
        else:
            try:
                example = instance.counterexample(law)
                if example is not None:
                    witness.update(counterexample=example)
                    status = "refuted"
            except Diagnostic as exc:
                if exc.code != "E_BUDGET":
                    raise
                witness.update(diagnostic=exc.record())
                status = "unknown"
        nodes[j] = batch.graph.add(f"fact/{name}/{key}", "premise", dict(atom=fact, witness=witness), status)
    applications = []
    for ref in routes:
        rule = rules[ref]
        absent = [facts[j][0] for j in rule.required if batch.graph.nodes[nodes[j]]["status"] != "available"]
        theorem = "examples/structures/shortcut.json" if builtin else rule.id
        match = batch.catalog.bind_lemma(ref, "structures.v1", theorem, [facts[j] for j in rule.required],
                                         goal, {"$m": instance.id}, absent=absent)
        parents = [nodes[j] for j in rule.required] + ["entry/" + ref]
        binding = dict(_binding(match), rule=rule.id, instantiations=rule.uses)
        applications.append(batch.application(f"apply/{name}/{ref}", claim, binding, parents,
                                              lambda r=rule: structures.render(r, instance), files))
    batch.graph.resolve(name, claim, applications)


def revise(session, spec, inputs, *, checks=64, cold=False):
    keys = ("schema", "withdrawn", "goals")
    fields(spec, "", (*keys, "rules") if type(spec) is dict and "rules" in spec else keys)
    if spec["schema"] != "orproof.proof-plan.v1":
        raise Diagnostic("E_SCHEMA", "/schema", "orproof.proof-plan.v1", spec["schema"])
    catalog_data = load(CATALOG)
    rules = _local_rules(spec.get("rules", {}), inputs, catalog_data)
    refs = [row["id"] + "@" + row["version"] for row in catalog_data["entries"]]
    withdrawn = _subset(spec["withdrawn"], "/withdrawn", refs)
    catalog = Catalog(catalog_data, withdrawn)
    goals = spec["goals"]
    if (type(goals) is not dict or not 1 <= len(goals) <= 128
            or any(type(n) is not str or not n.isidentifier() for n in goals)):
        raise Diagnostic("E_GOALS", "/goals", "1..128 named goals", "invalid")

    def construct(batch):
        for name, job in sorted(goals.items()):
            path = "/goals/" + name
            kinds = {"production": ("group", "case"), "capacity": ("group",), "shortcut": (), "structure": ()}
            if type(job) is not dict or type(job.get("kind")) is not str or job["kind"] not in kinds:
                raise Diagnostic("E_KIND", path + "/kind", sorted(kinds), job)
            fields(job, path, ("kind", "input", "routes", "withhold", *kinds[job["kind"]]))
            if type(job["input"]) is not str or job["input"] not in inputs:
                raise Diagnostic("E_INPUT", path + "/input", sorted(inputs), job["input"])
            if type(job["withhold"]) is not list:
                raise Diagnostic("E_TYPE", path + "/withhold", "list", job["withhold"])
            if job["kind"] in ("structure", "shortcut"):
                _structure(batch, name, job, inputs[job["input"]], rules)
            else:
                _capacity(batch, name, job, inputs[job["input"]])

    return session.check(catalog, construct, checks=checks, cold=cold)
