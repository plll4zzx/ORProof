"""Build and check allocation encodings. Method matches only authorize an attempt."""
from dataclasses import dataclass, replace

from core.formulations import Formulation, Link
from core.math import Diagnostic, fields, identity
from library.flow import Network, solve, verify
from .model import FlowModel, flow_model, original
from .structure import analyze


@dataclass(frozen=True)
class Branch:
    label: str
    network: Network
    offset: int


@dataclass(frozen=True)
class Rewrite:
    form: Formulation
    codec: FlowModel
    branches: tuple
    omitted: tuple

    def trace(self):
        return dict(self.form.trace(), excluded=self.omitted,
                    branches={b.label: dict(network=b.network.id, vertices=len(b.network.supply),
                                            arcs=len(b.network.arcs), fixed_cost=b.offset)
                              for b in self.branches})

    def propose(self, catalog):
        proofs = {}
        for b in self.branches:
            lookup(catalog, b.network)
            proofs[b.label] = solve(b.network)
        return dict(formulation=self.form.id, proofs=proofs)

    def replay(self, catalog, certificate):
        fields(certificate, "/certificate", ("formulation", "proofs"))
        if certificate["formulation"] != self.form.id:
            raise Diagnostic("E_SCOPE", "/formulation", self.form.id, certificate["formulation"])
        proofs = certificate["proofs"]
        fields(proofs, "/proofs", [b.label for b in self.branches])
        results, solutions = {}, []
        for b in self.branches:
            match = lookup(catalog, b.network)
            proof = proofs[b.label]
            check = verify(b.network, proof)
            row = results[b.label] = dict(match=match, checked=check)
            if check["status"] == "infeasible":
                continue
            decoded = self.codec.decode(proof["flow"])
            c, d = decoded["encoded_score"]
            if decoded["score"] != (c, d):
                raise Diagnostic("E_OBJECTIVE_MAP", "/normalized", "minimum parallel split", decoded)
            point = decoded["point"]
            actual = self.form.root.evaluate(point)
            encoded = (c+b.offset, d)
            # Equality is required on an exact branch. A dropped fee only yields
            # a lower bound. The raw flow never supplies the recovered objective.
            if self.form.relation != "relaxation":
                if not actual["feasible"] or actual["score"] != encoded:
                    raise Diagnostic("E_RECOVERY", "/score", encoded, actual)
            elif actual["score"] < encoded:
                raise Diagnostic("E_TRANSFER", "/lower", "nondecreasing source cost", actual)
            if actual["feasible"]:
                roundtrip = self.codec.encode(point)
                if b.network.value(roundtrip) != check["value"]:
                    raise Diagnostic("E_OBJECTIVE_MAP", "/encode", check["value"], "mismatch")
            row.update(encoded=encoded, point=point, original=actual)
            solutions.append(row)

        report = dict(branches=results, original_status="unknown", lower=None, upper=None, answer=None)
        if not solutions:
            if self.form.relation != "restriction":
                self.form.require_transfer("infeasible")
                report["original_status"] = "infeasible"
            return report
        best = min(solutions, key=lambda r: r["encoded"])
        if self.form.relation != "restriction":
            self.form.require_transfer("lower")
            report["lower"] = best["encoded"]
        if best["original"]["feasible"]:
            report.update(answer=best["point"], upper=best["original"]["score"], original_status="feasible")
            if report["lower"] == report["upper"]:
                report["original_status"] = "optimal"
        return report


def lookup(catalog, network):
    # Network construction checks integral supplies, bounds and costs. Re-run
    # the two independent queries and require the same version and substitution.
    facts = [["transshipment", network.id]]
    if sum(network.supply) == 0:
        facts.append(["balanced", network.id])
    if all(a.cost >= 0 for a in network.arcs):
        facts.append(["nonnegative_costs", network.id])
    backward = catalog.search(facts, ["solve", network.id, "minimize"])
    forward = catalog.search(facts)
    for match in backward:
        if (match in forward and match["entry"] == "residual_flow@1" and match["kind"] == "algorithm"
                and match["generator"] == "library.flow.solve" and match["status"] == "requires_replay"):
            return match
    raise Diagnostic("E_REPLAY", "/network", "available flow procedure", network.id)


def _capacity(net, j, lower, upper):
    arcs = list(net.arcs)
    arcs[j] = replace(arcs[j], lower=lower, upper=upper)
    return Network(net.supply, tuple(arcs))


def construct(s, root, fee, method, restrict):
    """Generate the networks after all matrix and score checks in structure.analyze."""
    analyze(s, root, fee)
    if fee is None:
        allowed = ("unit_flow", "omit_deadlines", "restrict_routes")
    else:
        allowed = ("split_activation", "omit_activation")
    if method not in allowed:
        raise Diagnostic("E_METHOD", "/method", list(allowed), method)
    codec = flow_model(s, original(s), relax_deadlines=method == "omit_deadlines")
    net = codec.network
    branches, excluded = (Branch("all", net, 0),), ()
    links = list(codec.form.links)
    relation = codec.form.relation
    if method == "restrict_routes":
        if type(restrict) is not int or not 0 <= restrict < len(s.buckets):
            raise Diagnostic("E_LABEL", "/restrict", "known bucket", restrict)
        relation = "restriction"
        branches = (Branch("restricted", _capacity(net, restrict, 0, 0), 0),)
        links[1] = replace(links[1], rows=(*links[1].rows, f"restrict/{restrict}/zero"))
    if method == "omit_activation":
        relation = "relaxation"
        links.append(Link(fee.rule.key, (), "relaxed"))
    if method == "split_activation":
        j, cap = fee.column, net.arcs[fee.column].upper
        branches = (Branch("closed", _capacity(net, j, 0, 0), 0),)
        if cap:
            branches += (Branch("open", _capacity(net, j, 1, cap), fee.amount),)
        else:
            excluded = (dict(branch="open", reason="zero_capacity", column=j),)
        links.append(Link(fee.rule.key, (f"arc/{j}/usage", "branch/fixed_cost")))
    encoded = identity("flow.partition.v1", [[(b.label, b.network.id, b.offset) for b in branches], excluded])
    primary = codec.form.objective_map[0]
    if method == "split_activation":
        primary += " + branch fixed cost"
    form = Formulation(root, method, encoded, relation, codec.form.encoder, codec.form.decoder,
                       (primary, codec.form.objective_map[1]), tuple(links), codec.form.parameter_map)
    return Rewrite(form, codec, branches, excluded)
