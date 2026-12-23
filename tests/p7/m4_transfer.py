"""Transfer one frozen selection policy to bounded integer tasks. No domain dispatch."""
from hashlib import sha256
from itertools import permutations
from math import gcd
from pathlib import Path
import argparse
import json
import sys

from checks import freeze
from core.math import Diagnostic, fields, identity, load, loads
from core.semantics import read
from core.synthesis.gap import Study
from tests.p7 import research_matrix as matrix
from tests.p7.unweighted import PIN, ROOT

PUBLIC = ROOT/"examples/p7/m4"
CASES = ("B07", "B08", "B05", "B06", "B09")
SCHEMA = "orproof.m4.transfer.v1"


def specification(task):
    fields(task, "", ("model", "ratio"))
    model = read(json.dumps(task["model"]).encode("ascii"))
    # Extract each mixed-radix digit with ORProof Nat operations. The initial
    # selection knows only the variable box, never a feasible point or cost.
    stride, output = 1, {}

    def quotient(d):
        return ["-", ["ceil_div", ["+", "picked", 1], d], 1]

    for variable in model["variables"]:
        width = variable["hi"] - variable["lo"] + 1
        digit = ["-", quotient(stride), ["*", width, quotient(stride * width)]]
        output[variable["name"]] = ["+", variable["lo"], digit]
        stride *= width
    spec = dict(schema="orproof.gap.v1", model=model, ratio=task["ratio"], fuel=100000,
                seed=[s["name"] for s in model["scenarios"]],
                allow=["change_program", "provide_proof"],
                constructor={"extent":stride, "guard":True, "score":"index", "return":output})
    return spec, Study(spec)


def family(model):
    """Conservative overlap screen. Ignore names, row groups, costs and ratio."""
    variables = model["variables"]
    if len(variables) > 6:
        raise ValueError("overlap_screen_limit")
    rows = []
    for scenario in model["scenarios"]:
        for row in scenario["rows"]:
            values = row["coefficients"] + [row["rhs"]]
            scale = (gcd(*values) or 1) * (1 if row["sense"] == "le" else -1)
            rows.append(tuple(x // scale for x in values))

    def ordering(order):
        box = [(variables[i]["lo"], variables[i]["hi"]) for i in order]
        constraints = sorted({tuple(r[i] for i in order) + (r[-1],) for r in rows})
        return box, constraints

    return identity("m4.family", min(map(ordering, permutations(range(len(variables))))))


def manifest():
    original = matrix.manifest()
    frozen = freeze.verify(expect=PIN)
    matrix.check(frozen["status"] == "unchanged", "protected files changed")
    known = [load(PUBLIC/(case+".json"))["model"] for case in CASES]
    known += [task["spec"]["model"] for task in original["tasks"]]
    return dict(schema=SCHEMA, baseline=PIN, inventory=frozen["current"],
                controller=identity("m3.plan", original), limits=matrix.LIMITS,
                modes=list(matrix.MODES), control="full", training=sorted(map(family, known)),
                profile="fixed_all.minimize", max_variables=6, max_points=64,
                policy="lean.instance.ratio", acceptance="open")


def batch(pin, paths, public):
    blobs, keys = [], []
    for path in paths:
        try:
            raw = path.read_bytes()
        except OSError:
            raw = None
        blobs.append(raw)
        keys.append(sha256(raw).hexdigest() if raw is not None else None)
    return blobs, keys, identity("m4.batch", [pin, public, keys])


def admit(blobs, keys, plan, public):
    seen = set() if public else set(plan["training"])
    for number, (raw, key) in enumerate(zip(blobs, keys, strict=True)):
        row = dict(index=number, sha256=key)
        try:
            if raw is None:
                raise ValueError("missing_input")
            if len(raw) > 65536:
                raise ValueError("input_size")
            spec, study = specification(loads(raw.decode("utf8")))
            row["family"] = family(spec["model"])
            if row["family"] in seen:
                raise ValueError("prior_exposure")
            seen.add(row["family"])
            if spec["constructor"]["extent"] > plan["max_points"]:
                raise ValueError("point_limit")
            row.update(status="admitted", spec=spec, parent=study.parent)
        except Diagnostic as exc:
            row.update(status="rejected", reason=exc.code, path=exc.path)
        except (ValueError, TypeError, RecursionError, OverflowError) as exc:
            row.update(status="rejected", reason=str(exc) if type(exc) is ValueError else type(exc).__name__)
        yield row


def trial(row, mode, plan):
    request = dict(spec=row["spec"], mode=mode, control=plan["control"],
                   rules=plan["limits"]["rules"], catalog=load(matrix.gap.CATALOG))
    state, obs = matrix.supervise(request, plan["limits"])
    reason = obs["interruption"]
    if reason:
        return dict(mode=mode, status=reason, state=state), obs
    trace = state["trace"]
    matrix.check(trace["parent"] == row["parent"] and trace["graph"]["budget"] == request["rules"],
                 "changed host or budget")
    if not obs["with_children"]:
        return dict(mode=mode, status="unmeasured", state=state), obs
    return dict(mode=mode, status=trace["status"], state=state), obs


def experiment(plan, blobs, keys, public, directory):
    matrix.check(manifest() == plan, "plan drift")
    directory.mkdir(parents=True, exist_ok=False)
    rows = list(admit(blobs, keys, plan, public))
    stamp = identity("m4.batch", [identity("m4.plan", plan), public, keys])
    matrix.save(directory/"intake.json", dict(plan=plan, public=public, batch=stamp, rows=rows))
    observations = []
    for row in rows:
        if row["status"] != "admitted":
            continue
        row["arms"] = []
        for mode in plan["modes"]:
            arm, observed = trial(row, mode, plan)
            row["arms"].append(arm)
            observations.append(observed)
            matrix.save(directory/f"{row['index']:03}-{mode}.json", dict(arm=arm, observation=observed))
            print(row["index"], mode, arm["status"], flush=True)
        row["status"] = row["arms"][-1]["status"]
    matrix.check(manifest() == plan, "plan drift")
    counts = {mode:sum(arm["status"] == "proved" for row in rows
                       for arm in row.get("arms", []) if arm["mode"] == mode) for mode in plan["modes"]}
    gains = [r["index"] for r in rows if r["status"] == "proved"
             and all(a["status"] == "open" for a in r["arms"][:-1])]
    evidence = dict(plan=plan, public=public, batch=stamp, tasks=len(rows), proved=counts, rows=rows,
                    structure_only=gains,
                    classification="public" if public else "unattested", acceptance="open")
    return dict(evidence=evidence, observations=observations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan")
    parser.add_argument("--tasks", type=Path, nargs="+")
    parser.add_argument("--batch")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--expect")
    args = parser.parse_args()
    plan = manifest()
    pin = identity("m4.plan", plan)
    if not any(vars(args).values()):
        print(pin)
        return 0
    matrix.check(args.plan == pin, "wrong frozen plan")
    public = args.tasks is None
    paths = args.tasks or [PUBLIC/(name+".json") for name in CASES]
    blobs, keys, stamp = batch(pin, paths, public)
    if not args.output:
        matrix.check(not (args.batch or args.replay or args.expect), "missing output directory")
        print(stamp)
        return 0
    matrix.check(args.batch == stamp and bool(args.replay) == bool(args.expect), "wrong intake or replay")
    if args.replay:
        old = json.loads(args.replay.read_bytes())
        matrix.check(identity(SCHEMA, old) == args.expect and old["evidence"]["plan"] == plan
                     and old["evidence"]["batch"] == stamp,
                     "wrong receipt or plan")
    report = experiment(plan, blobs, keys, public, args.output)
    matrix.save(args.output/"report.json", report)
    evidence = report["evidence"]
    print(json.dumps(dict(receipt=identity(SCHEMA, report), tasks=evidence["tasks"],
                          proved=evidence["proved"], structure_only=evidence["structure_only"],
                          classification=evidence["classification"])))
    matrix.check(not args.replay or old["evidence"] == evidence, "changed evidence")
    return 0 if all(row["status"] == "proved" and all(a["status"] in ("open", "proved")
                    for a in row["arms"]) for row in evidence["rows"]) else 2


if __name__ == "__main__":
    sys.exit(main())
