"""CLI extensions for typed tasks, policies and evidence."""
import argparse
from dataclasses import asdict
import json
from pathlib import Path

from .evidence import BUNDLE, bundle, replay
from .model import need
from .scheduling import Policy, jobs_of
from .synthesis import derive_task, synthesize


class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise ValueError("E_ARGS: " + message)


def save_new(path, obj):
    with Path(path).open("x", encoding="utf8") as out:
        json.dump(obj, out, indent=2)
        out.write("\n")


def program_command(cmd, model, obj, args, load):
    from .vc import compile_program
    from .runtime import execute

    parser = Parser(prog=f"orproof.py {cmd} MODEL PROGRAM", allow_abbrev=False)
    parser.add_argument("--max-states", type=int, default=10000)
    parser.add_argument("--contract")
    if cmd == "replay":
        parser.add_argument("counterexample")
    elif cmd == "check":
        parser.add_argument("--counterexample-out")
        parser.add_argument("--smt", action="store_true")
        parser.add_argument(
            "--compare", help="prove previous program first and reuse valid SMT goals"
        )
    else:
        parser.add_argument("certificate", nargs="?")
    opts = parser.parse_args(args)
    if cmd == "check":
        need(not opts.compare or opts.smt, "E_ARGS: --compare requires --smt")
    contract = None
    if opts.contract:
        contract = load(opts.contract)
        need(type(contract) is dict, "E_SCHEMA: expected contract object")
    program = compile_program(model, obj, contract)
    example = load(opts.counterexample) if cmd == "replay" else None
    report = execute(model, program, cmd, opts.max_states, example)
    if cmd == "check" and opts.smt and report["status"] != "inapplicable":
        from .smt import induction

        previous = compile_program(model, load(opts.compare), contract) if opts.compare else None
        report["induction"] = induction(model, program, previous=previous)
    if cmd == "check" and opts.counterexample_out and "counterexample" in report:
        save_new(opts.counterexample_out, report["counterexample"])
    if cmd == "run" and "evidence" in report:
        proof = report.pop("evidence")
        if opts.certificate:
            save_new(opts.certificate, proof)
    return report


def synthesis_command(args, load, derive_only=False):
    parser = Parser(
        prog="orproof.py derive" if derive_only else "orproof.py synthesize", allow_abbrev=False
    )
    parser.add_argument("task")
    parser.add_argument("--target", help="e.g. 4/3 or minimize")
    parser.add_argument("--reference", choices=["workload", "optimum"])
    parser.add_argument("--scope", choices=["family", "finite"])
    parser.add_argument("--nonworse", action="store_true")
    if derive_only:
        io = parser.add_mutually_exclusive_group()
        io.add_argument("--out", help="save the local derivation (new file)")
        io.add_argument("--verify", help="check a saved derivation without elimination")
    else:
        parser.add_argument("--rows", help="write per-case JSON lines (new file)")
        parser.add_argument("--policy-out", help="write the selected run policy (new file)")
        parser.add_argument("--program-out", help="write an editable algorithm program (new file)")
    opts = parser.parse_args(args)
    task = load(opts.task)
    need(type(task) is dict and type(task.get("contract")) is dict, "E_SCHEMA: expected task")
    for key, value in (("rho", opts.target), ("reference", opts.reference), ("scope", opts.scope)):
        if value is not None:
            task["contract"][key] = value
    if opts.nonworse:
        task["contract"]["nonworse"] = True
    if derive_only:
        if opts.verify:
            proof = load(opts.verify)
            need(type(proof) is dict, "E_PROJECTION: expected a derivation object")
            return derive_task(task, proof)
        report = derive_task(task)
        if opts.out:
            save_new(opts.out, report)
        return report
    paths = [Path(p).resolve() for p in (opts.policy_out, opts.rows, opts.program_out) if p]
    need(len(paths) == len(set(paths)), "E_OUTPUT: output paths overlap")
    need(not any(p.exists() for p in paths), "E_OUTPUT: file already exists")
    if opts.rows:
        with Path(opts.rows).open("x", encoding="utf8") as out:
            report = synthesize(task, lambda row: out.write(json.dumps(row) + "\n"))
    else:
        report = synthesize(task)
    if opts.policy_out and "selected" in report:
        save_new(opts.policy_out, report["selected"])
    if opts.program_out and "selected" in report:
        from .export import schedule_program

        save_new(opts.program_out, schedule_program(report["selected"]))
        report["export"] = {"schema": "orproof.algorithm.v1", "equivalence": "open"}
    return report


def compose_command(model, args, load, accept):
    parser = Parser(prog="orproof.py compose MODEL")
    parser.add_argument("steps", nargs="+")
    parser.add_argument("--out")
    opts = parser.parse_args(args)
    steps = []
    for arg in opts.steps:
        if arg == "workload":
            steps.append({"kind": "workload"})
            continue
        obj = load(arg)
        need(type(obj) is dict, "E_SCHEMA: expected evidence object")
        if set(obj) == {"point", "tree"}:
            steps.append({"kind": "tree", "certificate": obj})
        elif obj.get("schema") == BUNDLE:
            need(
                set(obj) == {"schema", "scope", "steps"} and obj["scope"] == asdict(model.scope),
                "E_SCOPE: bundle does not match model",
            )
            need(type(obj["steps"]) is list and obj["steps"], "E_EVIDENCE: missing steps")
            steps.extend(obj["steps"])
        else:
            steps.append(obj)
    obj = bundle(model, steps)
    report = accept(replay(model, obj))
    if opts.out:
        save_new(opts.out, obj)
    return report


def run_policy(model, obj, check_only, output):
    jobs = jobs_of(model)
    policy = Policy.parse(obj)
    if check_only:
        return {
            "scope": asdict(model.scope),
            "policy": obj,
            "parameter_conditions": "checked",
            "family_proof": "open",
        }
    (plan, cost), retry = policy.run(jobs)
    proof = bundle(
        model, [{"kind": "workload"}, {"kind": "point", "point": dict(zip(model.box, plan))}]
    )
    result = replay(model, proof)
    need(result["upper"] == cost, "E_COST: policy does not match model")
    if output:
        save_new(output, proof)
    return {**result, "retry": retry, "policy": obj}
