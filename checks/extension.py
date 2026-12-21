"""Review and replay a single P7 text program against a host-pinned inventory."""
import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import sys

from checks.freeze import LOCK, _stamp, verify
from checks.trace import ROOT
from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, identity, load, loads
from core.problem import declare
from core.program import lower, run
from core.program.implementation import interpreter
from frontends.program_text import parse


# The host supplies every path. Extension files cannot introduce more imports.
INPUTS = {
    "model": ("orproof.problem.v1", ()),
    "data": ("parameters", ("model",)),
    "contract": ("orproof.contract.v1", ("model", "data")),
    "analysis": ("orproof.analysis.v1", ("contract",)),
    "program": ("orproof.program.text.v1", ("analysis", "model")),
}


def _inventory(baseline):
    if type(baseline) is not str or not baseline:
        raise Diagnostic("E_BINDING", "/baseline", "external source pin", baseline)
    try:
        report = verify(ROOT, expect=baseline)
    except (KeyError, TypeError, ValueError, OSError) as exc:
        raise Diagnostic("E_BINDING", "/baseline", "verified source inventory", str(exc)) from exc
    if report["status"] != "unchanged":
        raise Diagnostic("E_BINDING", "/baseline", "unchanged protected sources", report["status"])
    return report


def _snapshot(paths, baseline, fuel, limit):
    if type(paths) is not dict or paths.keys() != INPUTS.keys():
        raise Diagnostic("E_SCOPE", "/paths", list(INPUTS), "missing or extra roles")
    if any(type(value) is not int or value <= 0 for value in (fuel, limit)):
        raise Diagnostic("E_BUDGET", "/budget", "positive integer fuel and limit", [fuel, limit])
    report = _inventory(baseline)
    files = load(ROOT / LOCK)["files"]
    if _stamp(files) != baseline:
        raise Diagnostic("E_BINDING", "/baseline", "stable lock", "changed during review")
    nodes, bodies = {}, {}
    for role, (schema, dependencies) in INPUTS.items():
        name = paths[role]
        path = PurePosixPath(name) if type(name) is str else None
        if (not path or not path.parts or path.is_absolute() or ".." in path.parts or path.as_posix() != name
                or "\\" in name or ":" in name or path.parts[0] not in ("examples", "library")
                or path.suffix != (".orp" if role == "program" else ".json")):
            raise Diagnostic("E_SCOPE", "/"+role, "repository declaration path", name)
        addition = report["additions"].get(name, {})
        expected = files.get(name) or addition.get("digest")
        if not expected or (role == "program" and addition.get("kind") != "declaration"):
            raise Diagnostic("E_SCOPE", "/"+role, "registered source and P7 text entry point", name)
        body = (ROOT/name).read_bytes()
        normalized = body if b"\0" in body else body.replace(b"\r\n", b"\n")
        if sha256(normalized).hexdigest() != expected:
            raise Diagnostic("E_BINDING", "/"+role, "inventoried file content", name)
        nodes[role] = dict(path=name, schema=schema, sha256=sha256(body).hexdigest(),
                           requires=list(dependencies))
        bodies[role] = body
    if _inventory(baseline)["current"] != report["current"]:
        raise Diagnostic("E_BINDING", "/inventory", "stable source tree", "changed during review")
    scope = dict(schema="orproof.extension.v1", operation="single_execution", baseline=baseline,
                 inventory=report["current"], interpreter=interpreter()["id"], sources=nodes,
                 budget=dict(fuel=fuel, limit=limit), family="open")
    return dict(scope=scope, id=identity("extension.scope", scope)), bodies


def review(paths, *, baseline, fuel=100000, limit=100000):
    """Produce a proposal for external review, without parsing any extension."""
    return _snapshot(paths, baseline, fuel, limit)[0]


def execute(paths, *, baseline, expect, fuel=100000, limit=100000, withdrawn=(), saved=None):
    proposal, bodies = _snapshot(paths, baseline, fuel, limit)
    if expect != proposal["id"]:
        raise Diagnostic("E_AUTHORITY", "/expect", "external approval for this scope", proposal["id"])
    scope = proposal["scope"]
    if type(withdrawn) not in (tuple, list, set, frozenset) or any(
            type(pin) is not str or len(pin) != 64 or set(pin) - set("0123456789abcdef") for pin in withdrawn):
        raise Diagnostic("E_WITHDRAWN", "/withdraw", "list of lowercase SHA-256 digests", "invalid")
    revisions = {expect, baseline, scope["inventory"], scope["interpreter"]}
    revisions.update(node["sha256"] for node in scope["sources"].values())
    blocked = sorted(revisions.intersection(withdrawn))
    if blocked:
        raise Diagnostic("E_WITHDRAWN", "/sources", "active approval and dependencies", blocked)

    # Decode the exact bytes just checked. Never take a path, action or budget
    # from the previous run, and never import extension Python or Lean code.
    def read(role):
        return loads(bodies[role].decode("utf8"))

    model = declare(read("model"))
    instance = model.bind(read("data"))
    raw = read("contract")
    family = type(raw) is dict and raw.get("scope") == "family"
    task = declare_analysis(declare_contract(model, raw, () if family else (instance,)), read("analysis"))
    program = lower(model, parse(bodies["program"].decode("utf8"))[0])
    trace = run(program, task, instance, fuel=fuel, limit=limit)
    receipt = dict(schema="orproof.extension-execution.v1", approval=proposal, task=task.id,
                   program=program.id, instance=instance.id, execution=trace, status=trace["status"])
    if saved is not None and identity("extension.run", saved) != identity("extension.run", receipt):
        raise Diagnostic("E_EVIDENCE", "/replay", "identical reconstructed execution", "changed")
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for role in INPUTS:
        parser.add_argument("--"+role, required=True)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--fuel", type=int, default=100000)
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--withdraw", action="append", default=[])
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--review", action="store_true")
    action.add_argument("--expect", help="Externally approved scope digest")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--save", type=Path)
    output.add_argument("--replay", type=Path)
    args = parser.parse_args()
    if args.review and (args.replay or args.withdraw):
        parser.error("review only proposes a scope")
    options = dict(paths={role: vars(args)[role] for role in INPUTS}, baseline=args.baseline,
                   fuel=args.fuel, limit=args.limit)
    try:
        if args.review:
            report = dict(status="proposed", **review(**options))
        else:
            saved = load(args.replay) if args.replay else None
            if args.replay and type(saved) is not dict:
                raise Diagnostic("E_EVIDENCE", "/replay", "execution receipt", "invalid")
            report = execute(**options, expect=args.expect, withdrawn=args.withdraw, saved=saved)
        if args.save:
            with args.save.open("x", encoding="utf8") as handle:
                json.dump(report, handle, sort_keys=True, indent=2)
    except Diagnostic as exc:
        report = dict(status="invalid", diagnostic=exc.record())
    except (OSError, ValueError, RecursionError) as exc:
        report = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(report, sort_keys=True, indent=2))
    return int(report["status"] not in ("proposed", "execution_checked"))


if __name__ == "__main__":
    sys.exit(main())
