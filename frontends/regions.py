"""Translate archived box trees and replay region proofs against a typed problem."""
import argparse
import json
import sys

from core.math import Diagnostic, canonical, fields, load
from core.problem import declare
from core.search.boxes import Ledger, MAX_NODES
from core.search.proofs import bundle, replay


def _axes(layout):
    return [f"{name}[{i}]" if vector else name
            for name, _, size, vector in layout.slots for i in range(size)]


def _decode(layout, point):
    keys = _axes(layout)
    fields(point, "/point", keys)
    return {k: canonical(v) for k, v in layout.unpack([point[key] for key in keys]).items()}


def translate(instance, tree, *, close=False):
    """Untrusted translation. All bounds, assignments and partitions are rechecked."""
    fields(tree, "/tree", ("point", "tree"))
    ledger = Ledger(instance)
    layout = ledger.layout
    names = _axes(layout)
    steps = []

    def emit(rule, **kwargs):
        if len(steps) >= MAX_NODES:
            raise Diagnostic("E_BUDGET", "/tree", MAX_NODES, len(steps))
        steps.append(dict(rule=rule, **kwargs))
        return len(steps) - 1

    incumbent = None
    if tree["point"] is not None:
        incumbent = emit("point", point=_decode(layout, tree["point"]))

    def visit(node, box, path):
        ledger.spend(len(box) + 1)
        if type(node) is list:
            if len(node) != 2 or node[0] not in names:
                raise Diagnostic("E_REGION", path, "decision slot and children", "invalid split")
            axis = names.index(node[0])
            lo, hi = box[axis]
            if lo == hi or type(node[1]) is not list or len(node[1]) != hi - lo + 1:
                raise Diagnostic("E_COVERAGE", path, "one branch per value of unfixed slot", node[0])
            refs = [visit(child, box[:axis] + ((v, v),) + box[axis+1:], f"{path}/1/{v-lo}")
                    for v, child in enumerate(node[1], lo)]
            return emit("cover", box=canonical(box), axis=axis, children=refs)
        if node not in ("point", "open", "cut", "empty"):
            raise Diagnostic("E_RULE", path, "point, open, cut or empty", node)
        if node == "point":
            if any(a != b for a, b in box):
                raise Diagnostic("E_LEAF", path, "singleton", box)
            values = layout.unpack([a for a, _ in box])
            ref = emit("point", point={k: canonical(v) for k, v in values.items()})
        else:
            ref = emit("empty" if node == "empty" else "interval", box=canonical(box))
        if node in ("point", "cut"):
            if incumbent is None:
                raise Diagnostic("E_PRUNE", path, "incumbent", None)
            return emit("prune", bound=ref, incumbent=incumbent)
        return ref

    root = visit(tree["tree"], layout.root, "/tree")
    return bundle(instance, steps, root, close=close)


def combine(instance, proof, *, average=None, legacy_point=None, close=False, goal="one"):
    """Append independent bounds and points without relabeling the supplied scope."""
    replay(instance, proof, goal=goal)
    layout = Ledger(instance).layout
    steps, root = list(proof["steps"]), proof["root"]
    if average is not None:
        steps.append(dict(rule="average", box=canonical(layout.root), variable=average))
        steps.append(dict(rule="tighten", left=root, right=len(steps)-1))
        root = len(steps)-1
    if legacy_point is not None:
        fields(legacy_point, "/legacy-point", ("kind", "point"))
        if legacy_point["kind"] != "point":
            raise Diagnostic("E_RULE", "/legacy-point/kind", "point", legacy_point["kind"])
        steps.append(dict(rule="point", point=_decode(layout, legacy_point["point"])))
    return dict(proof, steps=steps, root=root, close=close or proof["close"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("--data")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--tree")
    source.add_argument("--proof")
    parser.add_argument("--average")
    parser.add_argument("--legacy-point")
    parser.add_argument("--goal", choices=("one", "all"), default="one")
    parser.add_argument("--close", action="store_true")
    parser.add_argument("--emit", choices=("report", "proof", "exit"), default="report")
    args = parser.parse_args()
    try:
        instance = declare(load(args.problem)).bind(load(args.data) if args.data else {})
        proof = translate(instance, load(args.tree)) if args.tree else load(args.proof)
        if args.average is not None or args.legacy_point is not None:
            point = load(args.legacy_point) if args.legacy_point is not None else None
            if args.legacy_point is not None and point is None:
                raise Diagnostic("E_TYPE", "/legacy-point", "point record", None)
            proof = combine(instance, proof, average=args.average, legacy_point=point, goal=args.goal)
        result = replay(instance, proof, goal=args.goal)
        if args.close or args.emit == "exit":
            proof = dict(proof, close=True)
            result = replay(instance, proof, goal=args.goal)
        if args.emit == "proof":
            result = proof
        elif args.emit == "exit":
            if args.goal != "one":
                raise Diagnostic("E_GOAL", "/exit", "one", args.goal)
            result = (dict(kind="solution", point=result["point"], certificate=proof)
                      if result["point"] is not None else dict(kind="infeasible", certificate=proof))
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result.get("status") == "invalid")


if __name__ == "__main__":
    sys.exit(main())
