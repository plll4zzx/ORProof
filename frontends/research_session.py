"""Run bounded goal-directed search, then revise a proved program under the same contract."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from checks import freeze
from core.contracts import declare_contract
from core.math import Diagnostic, canonical, identity, scalar
from core.revision import require
from core.search.relaxation import derive
from core.synthesis.research import Pending, replay
from core.wire import MODULE, REPORT
from formal.relaxation import verify_ratio
from frontends.program_text import parse
from library import cover_discovery, cover_research

SCHEMA = "orproof.research-session.v1"
ROOT = freeze.ROOT / "examples/research"


def template(name):
    return parse(MODULE.read(ROOT/(name+".orp"), "/program"))[0]


def seed(graph):
    """Recover an executable constructor and the witness of its own proved route."""
    key = graph["discovery"]["recommendation"]
    if key is None:
        return None
    nodes = graph["nodes"]
    evidence = nodes[key]["evidence"]
    route = evidence["route"]
    edits = graph["proposals"][key.removeprefix("apply/")+".run"]["edits"]
    spec = template(route)
    require(identity("program.template", spec) == edits["template"], "E_VERSION", "/template",
            "discovered program", "changed")
    if route == "round":
        witness = nodes["apply/"+edits["optimum"]]["evidence"]["witness"]
        bindings = dict(primal=witness["primal"], threshold=nodes["apply/derive_threshold"]["evidence"]["value"])
    else:
        witness = nodes[key+".bound"]["evidence"]["witness"]
        bindings = dict(order=edits["order"])
    return dict(id=nodes[key]["id"], application=key, program=spec, bindings=bindings,
                witness=witness, answer=evidence["answer"], cost=evidence["cost"],
                lower=evidence["kernel"]["transfer"]["bound"])


def compose(base, kind, positions):
    """Attach a revision to the constructor, never to a constant copy of its output."""
    revision = template(kind)
    body = base["program"]["body"]
    require(revision["body"][0] == ["hole", "construct"] and body[-1] == ["return", {"x": "selected"}],
            "E_SCOPE", "/program", "selection constructor and continuation", "incompatible")
    program = dict(revision, body=body[:-1]+revision["body"][1:])
    edit = dict(probe=positions[0]) if kind == "drop" else dict(priority=positions)
    return dict(program=program, bindings={**base["bindings"], **edit})


def refine(base, instance, contract, factor, kind, positions, reason, previous=None):
    """Propose, execute and request a new original-space theorem. Never certify here."""
    parent = previous if previous and previous["adopted"] else None
    proposal = compose(parent["proposal"] if parent else base, kind, positions)
    row = dict(parent=parent["id"] if parent else base["id"], kind=kind, reason=reason, proposal=proposal,
               feedback=previous["id"] if previous else None,
               origin="agent", dependencies=[base["application"]], spent=2)
    try:
        trial = cover_research._execute(instance, contract, "revision", proposal["program"], proposal["bindings"])
        if isinstance(trial, Pending):
            row.update(status="unknown", execution=trial.evidence)
        else:
            row.update(trial, spent=3)
            step = derive(instance).step(base["witness"])
            proof = verify_ratio(instance, step, trial["answer"], factor)
            row.update(kernel=proof, status=proof["status"])
            if proof["status"] == "kernel_ratio_checked":
                row["cost"] = canonical(instance.evaluate(trial["answer"]).objective)
    except Diagnostic as exc:
        row.update(status="rejected", diagnostic=exc.record())
    return row


def value(number):
    return scalar("Rat", number, "/cost")


def run(data, goal, *, baseline, budget, rounds=2, absent=(), withdraw=(), prior=None, expected=None):
    require(type(budget) is int and 0 <= budget <= 256 and type(rounds) is int and 0 <= rounds <= 2,
            "E_BUDGET", "/session", "0..256 actions, 0..2 revisions", [budget, rounds])
    require((prior is None) == (expected is None), "E_REPLAY", "/prior", "report with independent digest", "missing")
    binding = dict(problem=data, goal=goal, budget=budget, baseline=baseline, absent=sorted(set(absent)),
                   withdraw=sorted(set(withdraw)), catalog=identity("catalog", MODULE.load(cover_discovery.CATALOG, "/catalog")))
    checkpoint = None
    if prior is not None:
        require(type(prior) is dict and prior.get("schema") == SCHEMA and identity(SCHEMA, prior) == expected,
                "E_REPLAY", "/prior", "original checkpoint", "changed")
        checkpoint = prior.get("rounds")
        require(type(checkpoint) is int and 0 <= checkpoint <= rounds and prior.get("binding") == binding,
                "E_VERSION", "/session", "same authority, input and total budget", "changed")
    require(freeze.verify(expect=baseline)["status"] == "unchanged", "E_VERSION", "/baseline", "frozen", "changed")
    graph = cover_discovery.discover(data, goal, budget=budget, absent=binding["absent"], withdraw=binding["withdraw"])
    instance = cover_research.problem(data)
    contract = declare_contract(instance.problem, graph["task"]["specification"], [instance])
    require(contract.id == graph["task"]["contract"], "E_VERSION", "/contract", "original", "changed")
    factor = goal["guarantees"][1]["amount"]
    base = seed(graph)
    best = base
    attempts = []
    spent = graph["spent"]
    weights = dict(instance.parameters)["w"]
    positions = sorted(range(len(weights)), key=lambda i: (-weights[i], i))

    for limit in range(rounds+1):
        if not best:
            stop = "no_proved_route"
        elif value(best["cost"]) <= value(base["lower"]):
            stop = "bound_met"
        elif attempts and attempts[-1]["status"] not in ("rejected", "kernel_ratio_checked"):
            stop = "unresolved"
        elif attempts and attempts[-1]["kind"] == "prune":
            stop = "policy_complete"
        elif budget-spent < 3:
            stop = "budget"
        else:
            stop = "checkpoint"
        snapshot = dict(schema=SCHEMA, binding=binding, graph=graph, seed=base, attempts=list(attempts),
                        rounds=limit, spent=spent, remaining=budget-spent, stop=stop,
                        recommendation=best["id"] if best else None, cost=best["cost"] if best else None,
                        scope="instance", acceptance="open", publication="withheld")
        if checkpoint == limit:
            replay(prior, snapshot)
        if limit == rounds or stop != "checkpoint":
            require(checkpoint is None or checkpoint <= limit, "E_REPLAY", "/rounds", "reachable checkpoint", limit)
            break
        if attempts:
            reason = "protect_feasibility" if attempts[-1]["status"] == "rejected" else "extend_single_edit"
            kind, indices = "prune", positions
        else:
            kind, reason = "drop", "largest_selected_weight"
            indices = [i for i in positions if best["answer"]["x"][i]]
        row = refine(base, instance, contract, factor, kind, indices, reason, attempts[-1] if attempts else None)
        spent += row["spent"]
        row["adopted"] = "cost" in row and value(row["cost"]) < value(best["cost"])
        row["id"] = identity("research.attempt.v1", row)
        if row["adopted"]:
            best = row
        attempts.append(row)
    require(freeze.verify(expect=baseline)["status"] == "unchanged", "E_VERSION", "/baseline", "frozen", "changed")
    return snapshot


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("--goal", required=True, type=Path)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--budget", type=int, required=True)
    parser.add_argument("--rounds", type=int, choices=(0, 1, 2))
    parser.add_argument("--withdraw-entry", action="append", default=[])
    parser.add_argument("--withdraw", action="append", default=[])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--resume", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--expect")
    parser.add_argument("--save", type=Path)
    args = parser.parse_args(argv)
    try:
        source = args.resume or args.replay
        require((source is None) == (args.expect is None), "E_REPLAY", "/prior", "checkpoint and digest", "missing")
        prior = REPORT.load(source, "/prior") if source else None
        require(not args.save or not args.save.exists(), "E_SCOPE", "/save", "unused file", "exists")
        require(not args.replay or args.rounds is None, "E_SCOPE", "/rounds", "saved replay length", "override")
        rounds = prior.get("rounds") if args.replay and type(prior) is dict else args.rounds
        result = run(MODULE.load(args.problem, "/problem"), MODULE.load(args.goal, "/goal"),
                     baseline=args.baseline, budget=args.budget, rounds=2 if rounds is None else rounds,
                     absent=args.withdraw_entry, withdraw=args.withdraw, prior=prior, expected=args.expect)
        digest = identity(SCHEMA, result)
        require(not args.replay or digest == args.expect, "E_REPLAY", "/report", "identical result", "changed")
        if args.save:
            payload = REPORT.encode(result, "/report", newline=True)
            with args.save.open("xb") as stream:
                stream.write(payload)
        graph = result["graph"]
        print(json.dumps(dict(digest=digest, status=graph["status"], scope=result["scope"], spent=result["spent"],
                              stop=result["stop"], initial=graph["discovery"]["recommendation"],
                              cost=result["cost"], recommendation=result["recommendation"],
                              routes=graph["discovery"]["matches"],
                              changes=[{k:v for k,v in r.items() if k in ("kind","reason","status","cost","adopted")}
                                       for r in result["attempts"]], replayed=bool(args.replay), acceptance="open")))
        return 0 if result["recommendation"] else 2
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        print(json.dumps(exc.record() if isinstance(exc, Diagnostic) else dict(error=str(exc))), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
