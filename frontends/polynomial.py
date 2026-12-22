"""Propose and independently replay real polynomial bounds on a pinned checkout."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from checks import vector_order
from checks.freeze import verify
from core.analysis.polynomial import propose
from core.math import Diagnostic, identity
from core.revision import require
from core.wire import MODULE, REPORT
from formal import kernel
from formal.polynomial import BRIDGE, generate

SCHEMA = "orproof.real-bounds.v1"


def module_inventory(log, roots):
    modules, totals = {}, []
    for line in log.splitlines():
        if line.startswith("ORPROOF_COUNT "):
            totals.append(int(line.split(" ", 1)[1]))
        if not line.startswith("ORPROOF_IMPORT "):
            continue
        _, name, location = line.split(" ", 2)
        path = (BRIDGE / location).resolve(strict=True)
        suffix = Path(*name.split(".")).with_suffix(".olean")
        owners = [k for k, root in roots.items() if root / suffix == path]
        require(kernel.NAME.fullmatch(name) and name not in modules and len(owners) == 1,
                "E_EVIDENCE", "/imports", "unique compiled module and origin", name)
        modules[name] = dict(package=owners[0], sha256=sha256(path.read_bytes()).hexdigest())
    require(totals == [len(modules)], "E_EVIDENCE", "/imports", "exhaustive inventory", totals)
    for name, owner in (("Init.Prelude", "lean"), ("ORProof.Audit", "ORProofF0"),
                        ("Mathlib.Analysis.Convex.Function", "mathlib"),
                        ("Mathlib.Analysis.Calculus.Deriv.Pow", "mathlib")):
        require(modules.get(name, {}).get("package") == owner, "E_EVIDENCE", "/imports", owner, name)
    return modules


def certify(scope, candidate, proposal, binding, baseline):
    source, names, verdict = generate(scope, candidate, proposal)
    env, roots = vector_order.environment(baseline)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Audit")
    require(built.returncode == 0, "E_KERNEL", "/build", "compiled Lean audit", "failed")
    source += vector_order.MODULES
    status, axioms, log = kernel.audited_module(BRIDGE, source, names)
    require(status == "accepted", "E_KERNEL", "/polynomial", "complete checked declaration set", status)
    env["modules"] = module_inventory(log, roots)
    require(env["packages"] == vector_order.packages(BRIDGE) and verify(expect=baseline)["status"] == "unchanged",
            "E_EVIDENCE", "/baseline", "stable source and dependencies", "changed")
    value = proposal["value"]
    proved = "originalOptimum" in names
    minimize = scope["model"]["direction"] == "minimize"
    return dict(schema=SCHEMA, binding=binding, inputs=dict(scope=scope, candidate=candidate),
                certificate=proposal, environment=env, module=kernel.digest(source), axioms=axioms,
                conclusion="global_optimum" if proved else "feasible_point", candidate_status=verdict,
                candidate_stationary=None if candidate is None else "stationary" in names,
                bounds=dict(lower=value if proved or not minimize else None,
                            upper=value if proved or minimize else None),
                convexity="proved" if "convexity" in names else "not_requested",
                scope="real_interval_instance", translation="trusted", implementation_refinement="open",
                search_completeness="open", stopping="open" if scope["model"]["stop"] else "not_requested",
                convergence="open", acceptance="open", publication="withheld")


def inputs(task, candidate):
    def read(path, loc):
        text = MODULE.read(path, loc)
        obj = MODULE.parse(text, loc)
        require(type(obj) is dict, "E_TYPE", loc, "object", "invalid")
        return obj, kernel.digest(text)

    scope, model_hash = read(task, "/task")
    witness, witness_hash = read(candidate, "/candidate") if candidate is not None else (None, None)
    return scope, witness, dict(task=model_hash, candidate=witness_hash)


def replay(scope, witness, binding, baseline, saved, expected):
    require(type(saved) is dict and identity(SCHEMA, saved) == expected and saved.get("binding") == binding
            and saved.get("schema") == SCHEMA and type(saved.get("environment")) is dict
            and saved["environment"].get("baseline") == baseline,
            "E_EVIDENCE", "/report", "pinned receipt for these files and baseline", "mismatch")
    # Feed only the mathematical witness to the checker. Never execute a saved
    # module or invoke candidate search when validating a receipt.
    result = certify(scope, witness, saved.get("certificate"), binding, baseline)
    require(identity(SCHEMA, result) == expected, "E_EVIDENCE", "/report", "same reconstructed receipt", "mismatch")
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", choices=("run", "replay"))
    parser.add_argument("task", type=Path)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--expect", help="separately retained digest for replay")
    args = parser.parse_args(argv)
    try:
        require((args.op == "replay") == (args.expect is not None), "E_SCOPE", "/expect",
                "digest only and always on replay", "mismatch")
        scope, witness, binding = inputs(args.task, args.candidate)
        if args.op == "replay":
            saved = REPORT.load(args.report, "/report")
            result = replay(scope, witness, binding, args.baseline, saved, args.expect)
        else:
            require(not args.report.exists(), "E_SCOPE", "/report", "unused output", "exists")
            result = certify(scope, witness, propose(scope, witness), binding, args.baseline)
            payload = REPORT.encode(result, "/report", newline=True)
            with args.report.open("xb") as out:
                out.write(payload)
        print(json.dumps(dict(status="replayed" if args.op == "replay" else "recorded",
                              digest=identity(SCHEMA, result), conclusion=result["conclusion"],
                              point=result["certificate"]["point"], bounds=result["bounds"],
                              candidate=result["candidate_status"], stationary=result["candidate_stationary"],
                              convexity=result["convexity"],
                              stopping=result["stopping"], acceptance="open")))
        return 0
    except Diagnostic as exc:
        error = exc.record()
    except (ValueError, TypeError, KeyError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        error = dict(code="E_REVIEW", reason=str(exc)[:240])
    print(json.dumps(dict(status="rejected", diagnostic=error, acceptance="open")))
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
