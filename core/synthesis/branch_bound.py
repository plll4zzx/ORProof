"""Translate an original integer bound goal into leaf obligations on an affine target."""
from time import perf_counter_ns
import json

from core.backends import discrete
from core.math import Diagnostic, fields, identity
from core.semantics import lower_witness, reify
from core.transforms.fixed import _sign
from core.transforms.symbolic import bound, side

SCHEMA = "orproof.branch-request.v1"


def ensure(ok, path, expected, actual):
    if not ok:
        raise Diagnostic("E_BRANCH", path, expected, actual)


def threshold(t, p, goal):
    fields(goal, "/goal", ("kind", "value"))
    expected = side(t, 0)["kind"]
    ensure(goal["kind"] == expected and type(goal["value"]) is int,
           "/goal", expected+" integer bound", goal)
    # ceil((normalized original goal - shift) / positive scale)
    return -((p["offset"]-_sign(t)*goal["value"])//p["scale"])


def validate(request):
    fields(request, "/request", ("schema", "goal", "budget", "actions"))
    ensure(request["schema"] == SCHEMA, "/schema", SCHEMA, request["schema"])
    b = request["budget"]
    fields(b, "/budget", ("splits", "dual_ms"))
    ensure(type(b["splits"]) is int and 0 <= b["splits"] <= 16 and
           type(b["dual_ms"]) is int and 0 <= b["dual_ms"] <= 30000,
           "/budget", "0..16 splits and 0..30000 ms per dual call", b)
    actions = request["actions"]
    ensure(type(actions) is list and len(actions) <= b["splits"],
           "/actions", "within split budget", "exceeded")
    for i, a in enumerate(actions):
        keys = ("path", "variable", "cut", "method")
        provided = type(a) is dict and a.get("method") == "provided"
        fields(a, f"/actions/{i}", keys+("left", "right") if provided else keys)
        ensure(type(a["path"]) is str and all(c in "LR" for c in a["path"]) and
               type(a["variable"]) is str and type(a["cut"]) is int and a["method"] in ("dual", "reuse", "provided"),
               f"/actions/{i}", "leaf, variable, integer cut and dual, reuse or provided", a)


def dual(q, ms):
    if ms == 0:
        return None
    try:
        import z3
    except (ImportError, OSError):
        return None
    deadline = perf_counter_ns()+ms*1000000
    ir = lower_witness(json.dumps(q, separators=(",", ":")).encode())
    model = discrete.prepare(ir.instance)
    _, weights = discrete._run(z3, model, True, deadline)
    # The remaining multipliers price box bounds, which are checked directly.
    return weights[:len(ir.instance.problem.constraints)] if weights is not None else None


def refine(q, i, k, left):
    variables = q["variables"].copy()
    v = variables[i]
    ensure(v["lo"] <= k < v["hi"], "/cut", "two nonempty integer ranges", k)
    variables[i] = dict(v, hi=k) if left else dict(v, lo=k+1)
    return dict(q, variables=variables)


def explore(src, dst, p, root, proposal, request, scope, *, prefix=(), replay=False):
    """Rebuild every visited box and certificate. Reuse never relies on stored bounds."""
    validate(request)
    t, q = reify(src), reify(dst)
    need = threshold(t, p, request["goal"])
    begin = root["certificate"]["normalized"]
    limit = request["budget"]["splits"]
    ms = request["budget"]["dual_ms"]
    actions = request["actions"]
    ensure(type(prefix) in (tuple, list) and len(prefix) <= len(actions) and
           (not replay or len(prefix) == len(actions)), "/steps", "all recorded actions", "wrong count")
    recovered = root["recovered"]
    if recovered:
        ensure(_sign(t)*request["goal"]["value"] <= _sign(t)*recovered["value"],
               "/goal", "compatible with existing feasible cost", request["goal"])
    nodes = {"": dict(task=q, weights=proposal["weights"], value=begin, id=scope)}
    leaves, steps = {""}, []
    effort = dict(new_duals=0, fallback=0, reuse=0, nodes=1)

    def original(z):
        return p["scale"]*z+p["offset"]

    def effective(path):
        return max(nodes[path[:j]]["value"] for j in range(len(path)+1))

    def remaining():
        return [path for path in sorted(leaves) if effective(path) < need]

    for j, action in enumerate(actions):
        path, name, cut = action["path"], action["variable"], action["cut"]
        ensure(path in remaining(), "/path", "unresolved current leaf", path)
        parent = nodes[path]
        ensure(name in dst.order, "/variable", "declared target variable", name)
        axis = dst.order.index(name)
        before = nodes[""]["value"]
        step = dict(action=action, axis=axis, children=[])
        for index, tag in enumerate("LR"):
            child = refine(parent["task"], axis, cut, index == 0)
            key = path+tag
            binding = identity("branch-child.v1", [parent["id"], action, key, child["variables"]])
            if j < len(prefix):
                old = prefix[j]
                ensure(type(old) is dict and type(old.get("children")) is list and len(old["children"]) == 2,
                       "/children", "both siblings", "missing")
                part = old["children"][index]
                ensure(type(part) is dict and part.get("id") == binding and "weights" in part,
                       "/child", binding, "substituted")
                weights, mode = part["weights"], part.get("mode")
            elif action["method"] == "provided":
                weights, mode = action["left" if index == 0 else "right"], "provided"
            else:
                weights = dual(child, ms) if action["method"] == "dual" else None
                mode = "reuse" if action["method"] == "reuse" else "fallback" if weights is None else "new_duals"
                if weights is None:
                    weights = parent["weights"]
            ensure(mode in ((action["method"],) if action["method"] != "dual" else
                            ("fallback", "new_duals") if ms else ("fallback",)),
                   "/mode", action["method"], mode)
            if mode == "provided":
                expected = action["left" if index == 0 else "right"]
                ensure(identity("weights", weights) == identity("weights", expected),
                       "/weights", "multipliers from the current action", "different")
                effort.setdefault("provided", 0)
            elif mode != "new_duals":
                ensure(identity("weights", weights) == identity("weights", parent["weights"]),
                       "/weights", "inherited multipliers", "different")
            proof = bound(child, weights)
            z = proof["normalized"]
            v = child["variables"][axis]
            step["children"].append(dict(id=binding, path=key, interval=[v["lo"], v["hi"]],
                                         weights=weights, mode=mode, certificate=proof))
            nodes[key] = dict(task=child, weights=weights, value=z, id=binding)
            effort[mode] += 1
            effort["nodes"] += 1
            leaves.add(key)
        leaves.remove(path)
        updates = []
        for length in range(len(path), -1, -1):
            key = path[:length]
            a = nodes[key]["value"]
            b, c = [nodes[key+s]["value"] for s in "LR"]
            z = max(a, min(b, c))
            nodes[key]["value"] = z
            updates.append(dict(path=key, previous=a, left=b, right=c, normalized=z))
        now = nodes[""]["value"]
        step.update(updates=updates, original_bound=side(t, original(now)),
                    improvement=original(now)-original(before))
        if j < len(prefix):
            ensure(identity("step", step) == identity("step", prefix[j]), f"/steps/{j}",
                   "regenerated branch, bounds and children", "different")
        steps.append(step)

    z = nodes[""]["value"]
    frontier = []
    for key in remaining():
        axes = [dict(variable=v["name"], first=v["lo"], last=v["hi"]-1)
                for v in nodes[key]["task"]["variables"] if v["lo"] < v["hi"]]
        frontier.append(dict(path=key, id=nodes[key]["id"], required=side(q, need),
                             current=side(q, effective(key)), cuts=axes))
    met = z >= need
    ensure(met == (not frontier), "/frontier", "exact coverage", "inconsistent tree")
    stop = ("met" if met else "budget_exhausted" if len(actions) == limit else
            "awaiting_action" if any(leaf["cuts"] for leaf in frontier) else "no_split")
    gap = None if recovered is None else _sign(t)*recovered["value"]-original(z)
    ensure(gap is None or gap >= 0, "/bounds", "compatible with the verified point", gap)
    return dict(steps=steps, effort=effort, frontier=frontier, remaining_splits=limit-len(actions),
                normalized_need=need, required_target=side(q, need), normalized=z, target_bound=side(q, z),
                initial=root["original_bound"], original_bound=side(t, original(z)),
                improvement=original(z)-original(begin), gap=gap, met=met, stop=stop)
