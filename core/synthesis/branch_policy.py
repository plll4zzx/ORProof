"""Host permissions and edits on unresolved leaves of a verified integer branch tree."""
from core.math import Diagnostic, fields
from core.synthesis import branch_bound as branch
from core.transforms.symbolic import bound

POLICY = "orproof.branch-policy.v1"


def require(ok, code, path, expected, actual):
    if not ok:
        raise Diagnostic(code, path, expected, actual)


def validate(policy):
    fields(policy, "/policy", ("schema", "rule", "request", "attempts", "permissions"))
    require(policy["schema"] == POLICY, "E_SCHEMA", "/policy/schema", POLICY, policy["schema"])
    require(policy["rule"] in ("bound.v1", "ceiling.v2"), "E_VERSION", "/rule",
            "supported certificate rule", policy["rule"])
    n = policy["attempts"]
    require(type(n) is int and 1 <= n <= 128, "E_BUDGET", "/attempts", "1..128", n)
    request = policy["request"]
    branch.validate(request)
    for i, a in enumerate(request["actions"]):
        require(a["method"] == "provided", "E_POLICY", f"/actions/{i}/method",
                "explicit seed multipliers", a["method"])
    perms = policy["permissions"]
    fields(perms, "/permissions", ("weights", "split"))
    for kind, paths in perms.items():
        require(type(paths) is list and len(paths) <= 256 and
                all(type(p) is str and len(p) <= request["budget"]["splits"]
                    and (kind == "split" or p) and all(c in "LR" for c in p) for p in paths)
                and len(set(paths)) == len(paths), "E_POLICY", "/permissions/"+kind,
                "distinct exact branch paths", paths)


def location(actions, path):
    """Pointer into the current request, independent of the order of sibling splits."""
    if not path:
        return None, None
    index = next(i for i, a in enumerate(actions) if a["path"] == path[:-1])
    return index, "left" if path[-1] == "L" else "right"


def box(target, actions, path):
    q = target
    axes = {v["name"]: i for i, v in enumerate(q["variables"])}
    for a in actions:
        parent = a["path"]
        if path.startswith(parent) and len(path) > len(parent):
            q = branch.refine(q, axes[a["variable"]], a["cut"], path[len(parent)] == "L")
    return q


def explain(receipt, permissions, remaining):
    request = receipt["request"]
    can_solve = request["budget"]["dual_ms"] > 0
    goals = []
    for leaf in receipt["tree"]["frontier"]:
        path = leaf["path"]
        i, side = location(request["actions"], path)
        edits = []
        methods = ["provided", "dual"] if can_solve else ["provided"]
        if remaining["attempts"]:
            if path in permissions["weights"]:
                edits.append(dict(kind="weights", path=path, methods=methods))
            if path in permissions["split"] and leaf["cuts"] and remaining["splits"]:
                edits.append(dict(kind="split", path=path, methods=methods+["reuse"], cuts=leaf["cuts"]))
        goals.append(dict(path=path, node=leaf["id"], current=leaf["current"], missing=leaf["required"],
                          source=f"/request/actions/{i}/{side}" if path else "/proposal/weights",
                          dependencies=[path[:j] for j in range(len(path))], allowed=edits))
    return goals


def authorize(receipt, permissions, remaining, patch):
    require(type(patch) is dict, "E_TYPE", "/patch", "object", type(patch).__name__)
    path, kind, method = (patch.get(k) for k in ("path", "kind", "method"))
    require(kind in ("weights", "split") and path in permissions[kind], "E_PERMISSION",
            "/patch/path", permissions, [kind, path])
    keys = ("kind", "path", "method")
    if kind == "split":
        keys += ("variable", "cut")
        require(remaining["splits"] > 0, "E_BUDGET", "/splits", "unused split", 0)
    if method == "provided":
        keys += ("weights",) if kind == "weights" else ("left", "right")
    fields(patch, "/patch", keys)
    goal = next((g for g in explain(receipt, permissions, remaining) if g["path"] == path), None)
    require(goal is not None, "E_BRANCH", "/patch/path", "unresolved leaf", path)
    choice = next((e for e in goal["allowed"] if e["kind"] == kind), None)
    require(choice is not None and method in choice["methods"], "E_PERMISSION",
            "/patch/method", goal["allowed"], method)
    if kind == "split":
        cut = patch["cut"]
        valid = next((c for c in choice["cuts"] if c["variable"] == patch["variable"]), None)
        require(valid is not None, "E_BRANCH", "/patch/variable", choice["cuts"], patch["variable"])
        require(type(cut) is int and valid["first"] <= cut <= valid["last"],
                "E_BRANCH", "/patch/cut", valid, cut)


def materialize(receipt, target, patch, *, saved=None):
    """Turn solver output into explicit rational witnesses. Recovery never invokes a solver."""
    req = receipt["request"]
    actions = req["actions"].copy()
    path, method = patch["path"], patch["method"]
    i, side = location(actions, path)
    old = actions[i][side] if path else receipt["proposal"]["weights"]
    q = box(target, actions, path)
    supplied = {}
    if saved is not None:
        names = ("weights",) if patch["kind"] == "weights" else ("left", "right")
        fields(saved, "/evidence", names if method == "dual" else ())

    def weights(child, name):
        if method == "dual":
            if saved is None:
                value = branch.dual(child, req["budget"]["dual_ms"])
            else:
                value = saved[name]
            supplied[name] = value
            value = old if value is None else value
        else:
            value = old if method == "reuse" else patch[name]
        try:
            bound(child, value)
        except Diagnostic as exc:
            pointer = "/patch/"+name if method == "provided" else "/evidence/"+name
            raise Diagnostic(exc.code, pointer+exc.path.removeprefix("/weights"),
                             exc.expected, exc.actual) from exc
        return value

    if patch["kind"] == "weights":
        actions[i] = dict(actions[i], **{side: weights(q, "weights")})
    else:
        name, k = patch["variable"], patch["cut"]
        axis = next(j for j, v in enumerate(q["variables"]) if v["name"] == name)
        actions.append(dict(path=path, variable=name, cut=k, method="provided",
                            left=weights(branch.refine(q, axis, k, True), "left"),
                            right=weights(branch.refine(q, axis, k, False), "right")))
    return dict(req, actions=actions), supplied
