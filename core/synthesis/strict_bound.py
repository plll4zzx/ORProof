"""Compute a candidate strict integer bound from one exact pre-split leaf."""
from core.math import identity
from core.semantics import reify
from core.synthesis.branch_policy import require
from core.transforms.symbolic import endpoints, side


def rounded(price):
    k, r, z = (price[key] for key in ("denominator", "residual", "normalized"))
    require(all(type(v) is int for v in (k, r, z)) and k > 0 and k*(z-1) < r <= k*z,
            "E_ROUND", "/price", "original ceiling of exact residual", [k, r, z])
    return r//k + 1


def propagate(initial, tree, path, price):
    """Rejoin up the path using the latest certified bounds of BOTH children."""
    values = {"": initial["certificate"]["normalized"]}
    prices = {"": initial["certificate"]}
    split = {}
    for index, step in enumerate(tree["steps"]):
        split[step["action"]["path"]] = index
        for child in step["children"]:
            prices[child["path"]] = child["certificate"]
            values[child["path"]] = child["certificate"]["normalized"]
        for update in step["updates"]:
            values[update["path"]] = update["normalized"]
    require(path in prices and path not in split and any(g["path"] == path for g in tree["frontier"]),
            "E_SCOPE", "/leaf", "open unsplit leaf", path)
    require(identity("prices", prices[path]) == identity("prices", price),
            "E_SCOPE", "/price", "current leaf multipliers", "mismatch")
    old = values[path]
    values[path] = new = rounded(price)
    joins = []
    for length in reversed(range(len(path))):
        key = path[:length]
        a, b, c = (values[s] for s in (key, key+"L", key+"R"))
        z = max(a, min(b, c))
        joins.append(dict(path=key, previous=a, left=b, right=c, normalized=z))
        values[key] = z
    return dict(path=path, previous=old, strict=new, joins=joins, normalized=values[""])


def derive(raw, recipe, receipt, link):
    require(receipt["id"] == link["branch"], "E_SCOPE", "/branch", "pre-edit receipt", link["branch"])
    tree = receipt["tree"]
    result = propagate(receipt["initial"], tree, link["path"], link["price"])
    src, dst, p, _, _ = endpoints(raw, recipe)
    z = result["normalized"]
    gain = p["scale"]*(z-tree["normalized"])
    gap = None if tree["gap"] is None else tree["gap"]-gain
    require(gain >= 0 and (gap is None or gap >= 0), "E_BOUND", "/gap", "consistent bounds", gap)
    return dict(result, target=side(reify(dst), z), original=side(reify(src), p["scale"]*z+p["offset"]),
                gain=gain, gap=gap, met=z >= tree["normalized_need"], optimal=gap == 0)
