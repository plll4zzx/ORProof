"""Link a host-owned research declaration using the existing typed IR and patch space."""
from copy import deepcopy
from dataclasses import dataclass
from typing import Mapping

from core.analysis import AnalysisTask, declare_analysis
from core.contracts import declare_contract
from core.knowledge import Catalog
from core.math import Diagnostic, SEMANTICS, fields, identity
from core.problem import Instance, declare
from core.program import lower
from core.synthesis.patches import PATCH, Slot, Space, Revision

SCHEMA = "orproof.task.v1"
COMPILED = "orproof.compiled-revision.v1"
CHANGE = "orproof.revise.v1"


def require(ok, code, path, expected, actual):
    if not ok:
        raise Diagnostic(code, path, expected, actual)


def template(source, slots):
    """Only existing choice sites and individual helper definitions may be opened."""
    spec = deepcopy(source)
    require(type(slots) is list, "E_TYPE", "/editable", "list", type(slots).__name__)
    seen = set()
    for i, row in enumerate(slots):
        loc = f"/editable/{i}"
        fields(row, loc, ("name", "path", "kind", "reads", "operations", "limit"))
        name, path, kind = row["name"], row["path"], row["kind"]
        require(type(name) is str and name.isidentifier(), "E_NAME", loc+"/name", "identifier", name)
        require(type(path) is str and path.startswith("/") and path not in seen,
                "E_SITE", loc+"/path", "unique program pointer", path)
        seen.add(path)
        for key in ("reads", "operations"):
            values = row[key]
            require(type(values) is list and all(type(s) is str and s.isidentifier() for s in values)
                    and len(set(values)) == len(values), "E_TYPE", loc+"/"+key, "distinct identifiers", values)
        limit = row["limit"]
        require(type(limit) is int and limit > 0, "E_BUDGET", loc+"/limit", "positive integer", limit)
        parts = path.split("/")[1:]
        node = spec
        for part in parts[:-1]:
            if type(node) is dict and part in node:
                node = node[part]
            elif type(node) is list and part in map(str, range(len(node))):
                node = node[int(part)]
            else:
                raise Diagnostic("E_SITE", loc+"/path", "existing program pointer", path)
        require(type(node) is list and parts[-1] in map(str, range(len(node))),
                "E_SITE", loc+"/path", "existing program pointer", path)
        index = int(parts[-1])
        if kind == "procedures":
            require(parts[:-1] == ["procedures"], "E_SITE", loc, "one helper", path)
            value = [node[index]]
        else:
            require(kind in ("guard", "expression") and parts[0] == "body" and node[0] == "choose"
                    and index == (3 if kind == "guard" else 4),
                    "E_SITE", loc, "choice guard or preference", path)
            value = node[index]
        node[index] = Slot(name, kind, value, tuple(row["reads"]), tuple(row["operations"]), limit)
    return spec


@dataclass(frozen=True)
class CompiledRevision:
    task_ref: str
    analysis: AnalysisTask
    instance: Instance
    space: Space
    revision: Revision
    sources: Mapping
    spans: Mapping
    units: Mapping
    library_refs: tuple
    catalog: Catalog
    parent: object = None
    projection: object = None
    documents: tuple = ()

    @property
    def id(self):
        return identity(COMPILED, [self.task_ref, self.parent, self.revision.id])

    def revise(self, change):
        fields(change, "/change", ("schema", "task", "base", "edits"))
        require(change["schema"] == CHANGE, "E_SCHEMA", "/change/schema", CHANGE, change["schema"])
        require(change["task"] == self.task_ref, "E_SCOPE", "/change/task", self.task_ref, change["task"])
        require(change["base"] == self.id, "E_STALE", "/change/base", self.id, change["base"])
        patch = dict(schema=PATCH, task=self.analysis.id, base=self.revision.id, edits=change["edits"])
        new = self.space.apply(self.revision, patch, writable=tuple(self.space.slots))
        # A helper slot cannot claim an adjacent definition or change its signature.
        before, after = self.revision.program.procedures, new.program.procedures
        signature = lambda p: (p.name, p.params, p.result)
        require(list(map(signature, before)) == list(map(signature, after)) and
                all(len(new.parts[s.name]) == 1 for s in self.space.slots.values() if s.kind == "procedures"),
                "E_SUBJECT", "/change/edits", "unchanged procedure signatures", "different")
        return CompiledRevision(self.task_ref, self.analysis, self.instance, self.space, new,
                                self.sources, self.spans, self.units, self.library_refs, self.catalog,
                                self.id, self.projection, self.documents)

    def index(self):
        task, revision = self.analysis, self.revision
        model, program = self.instance.problem, revision.program
        contract = task.contract
        subject = program.bind(task)
        goals = program.obligations(task)
        origins = {"problem/direction": dict(module="problem", path="/direction", value=model.direction)}
        for key, declarations in (("params", model.params), ("decisions", model.decisions)):
            for d in declarations:
                path = f"/{key}/{d.name}"
                origins["problem"+path] = dict(module="problem", path=path, declaration=d.key())
        for name, _ in self.instance.parameters:
            origins["instance/"+name] = dict(module="instance", path="/"+name, declaration="problem/params/"+name)
        for term in (*model.assumptions, *model.constraints, model.objective):
            origins["problem"+term.path] = dict(module="problem", path=term.path,
                                                 term=term.id)
        for i, guarantee in enumerate(contract.guarantees):
            path = f"/guarantees/{i}"
            origins["contract"+path] = dict(module="contract", path=path, term=identity("goal", guarantee.key()))
        sites = self.space.locations(revision)
        edits = {s for s, value in revision.parts.items() if value != self.space.slots[s].initial}
        for goal in goals:
            path = goal.get("path", "")
            source = dict(module="program", path=path, contract=f"/guarantees/{task.target}")
            if path in self.spans:
                source.update(line=self.spans[path][0], column=self.spans[path][1])
            for name in sorted(edits):
                for root in sites[name]["roots"]:
                    if path == root or path.startswith(root+"/") or root.rpartition("/")[0] == path:
                        source = dict(module="patch", node=name, path=path, contract=source["contract"])
            origins[goal["id"]] = source
        result = dict(schema=COMPILED, semantics=SEMANTICS, task_ref=self.task_ref, revision_ref=self.id,
                    parent=self.parent, source_refs=self.sources, problem_ref=model.id,
                    instance_ref=self.instance.id, contract_ref=contract.id, analysis_ref=task.id,
                    reference_ref=task.reference_id, program_ref=program.id, subject_ref=subject.id,
                    selector=subject.selector, actions=contract.actions, scope=contract.scope,
                    direction=model.direction, parameter_order=[p.name for p in model.params],
                    decision_order=[p.name for p in model.decisions], units=self.units,
                    transform_refs=[], library_refs=list(self.library_refs), editable_nodes=sites,
                    goal_refs=[g["id"] for g in goals], goals=goals, origin_map=origins,
                    trust_manifest=dict(decoding="python", typing="python", unit_check="labels_only",
                                        execution="interpreter", program_theorem="open", publication="withheld"))
        from core.dependencies import program_graph
        result["dependencies"] = program_graph(self)
        return self.projection.annotate(result) if self.projection else result


def assemble(manifest, modules, spans, *, projection=None, documents=()):
    fields(manifest, "", ("schema", "imports", "editable", "units", "transforms"))
    require(manifest["schema"] == SCHEMA, "E_SCHEMA", "/schema", SCHEMA, manifest["schema"])
    require((manifest["transforms"] == []) == (projection is None), "E_CAPABILITY",
            "/transforms", "checked projection or direct model", "unverified chain")
    fields(modules, "/imports", ("problem", "instance", "contract", "analysis", "program", "library"))
    instance = projection.fixed.instance if projection else declare(modules["problem"]).bind(modules["instance"])
    model = instance.problem
    raw = modules["contract"]
    family = type(raw) is dict and raw.get("scope") == "family"
    contract = declare_contract(model, raw, () if family else (instance,))
    if projection:
        require(contract.id == projection.fixed.contract.id, "E_SCOPE", "/contract",
                projection.fixed.contract.id, contract.id)
    analysis = declare_analysis(contract, modules["analysis"])
    units = manifest["units"]
    fields(units, "/units", ("parameters", "decisions", "objective"))
    for key, declarations in (("parameters", model.params), ("decisions", model.decisions)):
        fields(units[key], "/units/"+key, (v.name for v in declarations))
    for label in [units["objective"], *units["parameters"].values(), *units["decisions"].values()]:
        require(type(label) is str and bool(label.strip()), "E_UNIT", "/units", "nonempty unit", label)
    catalog = Catalog(modules["library"])
    refs = tuple((name, entry.revision) for name, entry in sorted(catalog.entries.items()))
    source = modules["program"]
    original = lower(model, source)
    space = Space(analysis, template(source, manifest["editable"]))
    require(original.id == space.seed.program.id, "E_SUBJECT", "/program", original.id, space.seed.program.id)
    task = identity(SCHEMA, [manifest, analysis.id, instance.id, space.id, refs])
    return CompiledRevision(task, analysis, instance, space, space.seed, deepcopy(manifest["imports"]),
                            spans, deepcopy(units), refs, catalog, projection=projection, documents=documents)
