"""ORProof 0.4 command line and compatibility API."""
import json
import sys
from pathlib import Path

from orproof_core.model import Model, need, interval, possible
from orproof_core.evidence import BUNDLE, replay, verify
from orproof_core.scheduling import POLICY
from orproof_core.cli import compose_command, run_policy, synthesis_command, program_command
from orproof_core.ir import ALGORITHM


def build(m, p):
    need(
        type(p) is dict and set(p) == {"choose", "order", "budget", "ensure"},
        "expected choose, order, budget, ensure",
    )
    need(p["choose"] in ("first", "widest"), "E_SPLIT: choose a non-singleton domain")
    need(p["order"] in ("low", "high", "bound"), "E_COVER: order must preserve every child")
    full = p["budget"] == "full"
    need(
        full or type(p["budget"]) is int and p["budget"] >= 0, "E_STOP: finite node budget or full"
    )
    need(p["ensure"] in ("bounds", "decide"), "E_GOAL: bounds or decide")
    need(
        full or p["ensure"] == "bounds",
        "E_GOAL: finite budget cannot guarantee decision on every input",
    )
    return {
        "variables": len(m.box),
        "constraints": len(m.rules),
        "normalize": m.sign,
        "obligations": {
            "enclosure": "structural interval evaluation",
            "partition": "split a non-singleton variable into every singleton",
            "termination": "decreasing number of non-singleton variables",
            "stop": "retain all unfinished boxes" if not full else "no unfinished boxes",
        },
        "guarantee": "optimal or infeasible" if full else "sound bounds, witness optional",
    }


def solve(m, p):
    build(m, p)
    best = None
    point = None
    nodes = 0

    def visit(box):
        nonlocal best, point, nodes
        if p["budget"] != "full" and nodes >= p["budget"]:
            return "open"
        nodes += 1
        l = m.lower(box)
        if l is None:
            return "empty"
        if best is not None and l >= best:
            return "cut"
        free = [k for k, (a, b) in box.items() if a < b]
        if not free:
            point = {k: v[0] for k, v in box.items()}
            best = l
            return "point"
        k = free[0] if p["choose"] == "first" else max(free, key=lambda k: box[k][1] - box[k][0])
        a, b = box[k]
        children = [{**box, k: (x, x)} for x in range(a, b + 1)]
        order = list(range(len(children)))
        if p["order"] == "high":
            order.reverse()
        if p["order"] == "bound":

            def score(i):
                z = m.lower(children[i])
                return (z is None, z)

            order.sort(key=score)
        proofs = [None] * len(order)
        for i in order:
            proofs[i] = visit(children[i])
        return [k, proofs]

    tree = visit(m.box)
    return {"point": point, "tree": tree}, nodes


def load(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, "E_SCHEMA: duplicate JSON key " + key)
            result[key] = value
        return result

    return json.loads(Path(path).read_text(encoding="utf-8-sig"), object_pairs_hook=unique)


def main(argv):
    argv = list(argv)
    need(argv, "expected check, run, verify, replay, compose, derive, synthesize or lp")
    if argv in (["--help"], ["-h"]):
        return {
            "version": "0.4",
            "usage": [
                "derive TASK [--target RHO] [--reference workload|optimum] [--out FILE | --verify FILE]",
                "synthesize TASK [--target RHO] [--nonworse] [--policy-out FILE] [--program-out FILE] [--rows FILE]",
                "check MODEL POLICY [--data FILE] [--decide]",
                "run MODEL POLICY [CERTIFICATE] [--data FILE] [--decide]",
                "check MODEL PROGRAM [--contract FILE] [--counterexample-out FILE] [--max-states N] [--data FILE] [--smt [--compare PREVIOUS]]",
                "run MODEL PROGRAM [CERTIFICATE] [--contract FILE] [--max-states N] [--data FILE]",
                "replay MODEL PROGRAM COUNTEREXAMPLE [--contract FILE] [--max-states N] [--data FILE]",
                "verify MODEL CERTIFICATE [--data FILE] [--decide]",
                "compose MODEL STEP... [--data FILE] [--out FILE] [--decide]",
                "lp MODEL WITNESS [--decide]",
            ],
        }
    if argv[0] in ("synthesize", "derive"):
        return synthesis_command(argv[1:], load, argv[0] == "derive")
    data = None
    data_path = None
    if "--data" in argv:
        i = argv.index("--data")
        need(i + 1 < len(argv) and argv[0] != "lp", "E_DATA: expected --data FILE for ORP")
        data_path = argv[i + 1]
        data = load(data_path)
        need(type(data) is dict, "E_DATA: expected parameter object")
        del argv[i : i + 2]
    pin = "--decide" in argv
    if pin:
        argv.remove("--decide")
    cmd = argv[0]
    need(
        len(argv) == 3
        or (cmd in ("check", "run", "replay") and len(argv) >= 3)
        or (cmd == "compose" and len(argv) >= 3),
        "expected command model input [certificate-output] [--decide]",
    )

    def accept(r):
        need(
            not pin or r["status"] in ("optimal", "infeasible"),
            "E_GOAL: result does not prove decision",
        )
        return r

    if cmd == "lp":
        from linear import verify_lp

        return accept(verify_lp(load(argv[1]), load(argv[2])))
    m = Model(Path(argv[1]).read_text(encoding="utf8"), data)
    if cmd == "compose":
        return compose_command(m, argv[2:], load, accept)
    obj = load(argv[2])
    if cmd == "verify":
        if type(obj) is dict and obj.get("schema") == BUNDLE:
            return accept(replay(m, obj))
        return accept(verify(m, obj))
    if cmd in ("run", "check", "replay") and type(obj) is dict and obj.get("schema") == ALGORITHM:
        need(not pin, "E_GOAL: algorithm checks do not imply a complete decision")
        return program_command(cmd, m, obj, argv[3:], load)
    need(cmd != "replay", "E_PROGRAM: replay expects an algorithm")
    need(len(argv) == 3 or (cmd == "run" and len(argv) == 4), "E_ARGS: unexpected arguments")
    if pin:
        need(
            type(obj) is dict and obj.get("budget") == "full",
            "E_GOAL: pinned decision requires complete search",
        )
    if cmd in ("check", "run") and type(obj) is dict and obj.get("schema") == POLICY:
        return run_policy(m, obj, cmd == "check", argv[3] if len(argv) == 4 else None)
    if cmd == "check":
        return build(m, obj)
    need(cmd == "run", "expected check, run, verify or lp")
    c, n = solve(m, obj)
    v = accept(verify(m, c))
    need(obj["ensure"] != "decide" or v["status"] in ("optimal", "infeasible"), "unresolved goal")
    if len(argv) > 3:
        dest = Path(argv[3])
        inputs = argv[1:3] + ([data_path] if data_path else [])
        need(dest.resolve() not in [Path(a).resolve() for a in inputs], "would overwrite input")
        dest.write_text(json.dumps(c, indent=1) + "\n", encoding="utf8")
    return {**v, "visited": n}


if __name__ == "__main__":
    try:
        print(json.dumps(main(sys.argv[1:]), ensure_ascii=False))
    except (
        ValueError,
        TypeError,
        IndexError,
        KeyError,
        OSError,
        RecursionError,
        ZeroDivisionError,
        OverflowError,
    ) as e:
        print(json.dumps({"error": str(e)}, ensure_ascii=False))
        sys.exit(1)
