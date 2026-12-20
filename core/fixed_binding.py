"""Attach an independently derived source relation to a typed fixed-decision task."""
from dataclasses import dataclass
import json

from core.math import identity
from core.revision import require
from core.semantics import inspect, lower


@dataclass(frozen=True)
class FixedBinding:
    allocation_text: str
    manifest_text: str
    proposed: bytes
    expected: bytes
    fixed: object
    summary: dict
    source: dict
    base: object
    roots: dict
    adapter: object

    @property
    def id(self):
        return identity("fixed-binding.v1", [self.fixed.id, self.source])

    def annotate(self, index):
        index["transform_refs"] = [self.id]
        index["projection"] = self.source
        index["quantifier"] = "exists_fixed_forall"
        index["trust_manifest"].update(unit_check="source_schema_and_projection",
                                       projection="python_exhaustive", proof_backend="lean_delivery",
                                       business_optimality="open")
        origins = index["origin_map"]
        pos = 0
        for i, (case, rows) in enumerate(self.fixed.links):
            for j, rule in enumerate(rows):
                key = next(k for k, item in self.source["clauses"].items()
                           if item["scenario"] == case and rule in item["rows"])
                path = self.fixed.instance.problem.constraints[pos].path
                origins["problem"+path].update(path=f"/scenarios/{i}/rows/{j}", scenario=case,
                                              snapshot=self.source["snapshots"][case]["id"], clause=key)
                pos += 1
        for key, item in self.source["clauses"].items():
            ref = identity("projection-obligation", [index["revision_ref"], self.id, key])
            index["goal_refs"].append(ref)
            index["goals"].append(dict(id=ref, kind=item["mode"], status=(
                "outside_scope" if item["mode"] == "outside_feasibility" else "open")))
            origins[ref] = dict(module="instance", path=item["source"], scenario=item["scenario"], clause=key)
        return index

    def validate(self, execution):
        require(execution.get("status") == "execution_checked", "E_EVIDENCE", "/projection/exit",
                "checked decision", execution.get("status"))
        output = execution["output"]
        stats = self.adapter.crosscheck(self.base, self.roots, self.fixed, self.summary)
        require(stats["checked"] == self.source["source_points"], "E_EVIDENCE",
                "/projection/coverage", "full original domain", stats["checked"])
        has_point = stats["common"] > 0
        kind = "solution" if has_point else "infeasible"
        require(output["kind"] == kind, "E_EVIDENCE", "/projection/answer", kind, output["kind"])
        decision, costs = None, {}
        if has_point:
            decision = self.adapter.recover(self.base, output["point"])
            for name, root in self.roots.items():
                check = root.evaluate({"x": decision})
                require(check["feasible"], "E_EVIDENCE", "/projection/"+name, "same feasible point", "violated")
                costs[name] = list(check["score"])
        return dict(stats, binding=self.id, quantifier="exists_fixed_forall",
                    status="common_witness" if has_point else "no_common_decision",
                    decision=None if decision is None else list(decision), observed_scores=costs,
                    business_optimality="open", publication="withheld")


def bind(manifest, modules, sources, adapter):
    transform, = manifest["transforms"]
    original, base, roots, source = adapter.project(modules["instance"], transform)
    expected = json.dumps(original, ensure_ascii=True, separators=(",", ":")).encode()
    proposed = sources["problem"].encode("utf8")
    fixed = lower(proposed)
    summary = inspect(expected, fixed)
    units = manifest["units"]
    wanted = dict(parameters={}, decisions={v: fixed.unit for v in fixed.order}, objective=fixed.unit)
    require(units == wanted, "E_UNIT", "/units", wanted, units)
    # Keep the imported text, not a serialization of the Python snapshot.
    declaration = json.dumps(manifest, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return FixedBinding(sources["instance"], declaration, proposed, expected, fixed, summary,
                        source, base, roots, adapter)
