"""Freeze before selection, bind answer-free inputs, and rerun the whole study."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import platform
from random import Random
import re
import secrets
import subprocess
import time

from core.math import Diagnostic, fields, identity, load
from formal import kernel
from tests.p7 import m4_sample, m4_symbolic as agent, m4_transfer as transfer
from tests.p7.research_matrix import check, save

SCHEMA = "orproof.m4.challenge.v1"
MODES = ("box", "full", "refine")
BUDGET = 10000
TACTICS = ("omega", "grind")
OLD_DRAWS = ("4063728b4974c3538d5a85965ed5be3a", "241cfbaa05fe39cc11dd501a9afac3af",
             "6eda9670b282442cadca2575f83646c8", "26f416cbdb4fa1601b8294ec7fd454fb")


def now():
    return datetime.now(timezone.utc).isoformat()


def stamp(obj):
    return identity(SCHEMA, obj)


def build():
    version = kernel.build(kernel.ROOT)
    kernel.lake(kernel.ROOT, "build", "ORProof.Gap").check_returncode()
    return version


def policy():
    base = transfer.manifest()
    seen = set(base["training"])
    for seed in OLD_DRAWS:
        seen.update(transfer.family(m4_sample.sample(seed, n)["model"]) for n in (3, 4, 5))
    for seed in ("regression", "feac7d65c1c3945287866dc3bf38a26e"):
        seen.update(transfer.family(agent.parse(draw(seed, n))[0]) for n in (3, 4, 5))
    wide = m4_sample.sample("s", 4)["model"]
    for variable in wide["variables"]:
        variable["hi"] = 1000000
    seen.add(transfer.family(wide))
    return dict(schema=SCHEMA, baseline=base["baseline"], inventory=base["inventory"],
                training=sorted(seen), modes=list(MODES), solver_ms=BUDGET, kernel_seconds_per_attempt=120, tactics=list(TACTICS),
                profile="fixed_all.minimize.feasible", variables=6, bytes=65536, acceptance="open")


def freeze(directory, prior):
    plan = policy()
    seen = set(plan["training"])
    for path, pin in prior:
        old = load(path)
        check(stamp(old) == pin, "exposure history mismatch")
        seen.update(old["exposure"])
    record = dict(plan=plan, exposure=sorted(seen), prior=[pin for _, pin in prior], frozen=now())
    directory.mkdir(parents=True)
    save(directory/"freeze.json", record)
    return stamp(record)


def verify_selection(record, selection):
    fields(selection, "", ("freeze", "actor", "selected", "contacts", "inputs", "draw"))
    check(selection["freeze"] == stamp(record), "freeze mismatch")
    actor = selection["actor"]
    check(type(actor) is str and actor.strip(), "missing evaluator")
    check(type(selection["inputs"]) is list and selection["inputs"] and
          all(type(h) is str and re.fullmatch("[0-9a-f]{64}", h) for h in selection["inputs"]),
          "invalid ordered commitments")
    if selection["draw"] is not None:
        seed = selection["draw"]
        check(type(seed) is str and actor == "internal" and selection["inputs"] ==
              [sha256(draw(seed, n)).hexdigest() for n in (3, 4, 5)], "changed draw")
    previous = datetime.fromisoformat(record["frozen"])
    selected = datetime.fromisoformat(selection["selected"])
    check(previous < selected, "selection before freeze")
    previous = selected
    check(type(selection["contacts"]) is list and selection["contacts"], "missing contacts")
    for event in selection["contacts"]:
        fields(event, "", ("actor", "at", "role"))
        at = datetime.fromisoformat(event["at"])
        check(event["role"] in ("select", "custody") and event["actor"] == actor and
              at >= previous, "premature exposure or reordered contact")
        previous = at
    check(selection["contacts"][0] == dict(actor=actor, at=selection["selected"], role="select"),
          "missing selection event")
    return previous


def register(directory, selection):
    record = load(directory/"freeze.json")
    check(record["plan"] == policy(), "source drift")
    last = verify_selection(record, selection)
    registered = now()
    check(last <= datetime.fromisoformat(registered), "future contact")
    entry = dict(selection=selection, registered=registered)
    save(directory/"registered.json", entry)
    return stamp(entry)


def draw(seed, n):
    """Synthetic transfer exercise. No solver call or solution in selection."""
    rng = Random(f"{seed}/{n}")
    variables = [dict(name=f"v{i}", lo=0, hi=rng.randint(100000, 999999)) for i in range(n)]
    scenarios = []
    for i in range(n):
        # A mix of shared demand and capacity constraints with changing signs.
        a = [rng.randrange(4) for _ in variables]
        a[i] = rng.randint(1, 5)
        sign = rng.choice([-1, 1])
        row = dict(rule="require", coefficients=[sign*x for x in a],
                   sense="ge" if sign == 1 else "le", rhs=sign*rng.randint(10, 500))
        cap = dict(rule="capacity", coefficients=[rng.randint(1, 5) for _ in variables],
                   sense="le", rhs=10000*n)
        scenarios.append(dict(name=f"s{i}", rows=[row, cap]))
    model = dict(schema="orproof.fixed.v1", unit="cost", quantifier="fixed_all",
                 coverage="complete", guarantee="feasible", direction="minimize",
                 variables=variables, scenarios=scenarios, constant=0,
                 objective=[rng.randint(1, 12) for _ in variables])
    return agent.encode(dict(model=model, ratio=1))


def rehearse(directory, pin):
    record = load(directory/"freeze.json")
    check(stamp(record) == pin and record["plan"] == policy(), "wrong freeze")
    seed = secrets.token_hex(16)
    selected = now()
    blobs = [draw(seed, n) for n in (3, 4, 5)]
    selection = dict(freeze=pin, actor="internal", selected=selected, draw=seed,
                     contacts=[dict(actor="internal", at=selected, role="select")],
                     inputs=[sha256(b).hexdigest() for b in blobs])
    key = register(directory, selection)
    for i, raw in enumerate(blobs):
        with (directory/f"task{i}.json").open("xb") as stream:
            stream.write(raw)
    return key


def admit(raw, key, seen):
    check(sha256(raw).hexdigest() == key, "commitment_mismatch")
    model, factor = agent.parse(raw)
    family = transfer.family(model)
    check(family not in seen, "prior_exposure")
    seen.add(family)
    return model, factor, family


def trial(model, factor, mode, path):
    history, state = agent.propose(model, mode, BUDGET)
    result = dict(mode=mode, history=history, status=state)
    save(path.with_suffix(".json"), result)
    if state != "candidate":
        return result
    result["attempts"] = []
    for tactic in TACTICS:
        source, names = agent.render(model, factor, history, tactic)
        path.with_suffix(f".{tactic}.lean").write_text(source, encoding="utf8")
        try:
            status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
        except subprocess.TimeoutExpired:
            status, axioms, log = "timeout", {}, "Lean timeout"
        path.with_suffix(f".{tactic}.log").write_text(log, encoding="utf8")
        attempt = dict(tactic=tactic, status=status, proof=kernel.digest(source), axioms=axioms)
        result["attempts"].append(attempt)
        save(path.with_suffix(f".{tactic}.json"), attempt)
        result["status"] = status
        # Only an open arithmetic proof may trigger a new search. Never
        # retry malformed evidence, timeouts or policy rejections as successes.
        if status != "open" or "omega could not prove the goal" not in log:
            break
    return result


def run(directory, pin, tasks, output, expect=None):
    record = load(directory/"freeze.json")
    entry = load(directory/"registered.json")
    check(stamp(entry) == pin and record["plan"] == policy(), "selection or plan drift")
    selection = entry["selection"]
    last = verify_selection(record, selection)
    check(last <= datetime.fromisoformat(entry["registered"]) <= datetime.now(timezone.utc),
          "invalid disclosure order")
    commitments = selection["inputs"]
    check(len(tasks) == len(commitments), "changed task count")
    seen = set(record["exposure"])
    output.mkdir(parents=True)
    save(output/"contact.json", dict(registration=pin, opened=now(), environment=platform.platform(),
                                     replay=expect))
    version = build()
    save(output/"toolchain.json", dict(lean=version))
    rows, timings = [], []
    for i, (path, key) in enumerate(zip(tasks, commitments, strict=True)):
        row = dict(index=i, expected=key, arms=[])
        rows.append(row)
        try:
            with path.open("rb") as stream:
                raw = stream.read(65537)
            check(len(raw) <= 65536, "input_size")
            row["observed"] = sha256(raw).hexdigest()
            (output/f"input{i}.json").write_bytes(raw)
            model, factor, family = admit(raw, key, seen)
            row.update(family=family, status="admitted")
        except (OSError, ValueError, RecursionError, OverflowError, TypeError) as exc:
            reason = exc.code if isinstance(exc, Diagnostic) else (
                str(exc) if type(exc) is ValueError else type(exc).__name__)
            row.update(status="rejected", reason=reason)
        save(output/f"intake{i}.json", row)
        if row["status"] == "rejected":
            continue
        for mode in MODES:
            start = time.monotonic_ns()
            try:
                result = trial(model, factor, mode, output/f"{i}-{mode}")
            except Diagnostic as exc:
                result = dict(mode=mode, status="open", reason=exc.code)
            timings.append(dict(index=i, mode=mode, ns=time.monotonic_ns()-start))
            row["arms"].append(result)
            save(output/f"{i}-{mode}-result.json", result)
        row["status"] = row["arms"][-1]["status"]
    save(output/"timings.json", timings)
    check(record["plan"] == policy(), "source drift during experiment")
    totals = {m:sum(a["status"] == "accepted" for r in rows for a in r["arms"] if a["mode"] == m)
              for m in MODES}
    revised = [r["index"] for r in rows if r["status"] == "accepted" and
               len(r["arms"][-1]["history"]) > 1]
    report = dict(registration=pin, revised=revised, rows=rows, denominator=len(rows), totals=totals,
                  exposure=sorted(seen), acceptance="open",
                  classification="development" if selection["draw"] is not None else "unattested")
    save(output/"report.json", report)
    receipt = stamp(report)
    print(receipt, flush=True)
    check(expect is None or receipt == expect, "changed replay")
    complete = all(a["status"] in ("infeasible_candidate", "accepted") for r in rows for a in r["arms"])
    return 0 if complete and len(revised) == len(rows) else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("freeze").add_argument("--prior", action="append", nargs=2, default=[])
    commands.add_parser("register").add_argument("selection", type=Path)
    commands.add_parser("rehearse").add_argument("pin")
    for name in ("run", "replay"):
        cmd = commands.add_parser(name)
        cmd.add_argument("pin")
        if name == "replay":
            cmd.add_argument("expect")
            cmd.add_argument("output", type=Path)
        cmd.add_argument("tasks", nargs="+", type=Path)
    args = parser.parse_args()
    directory = args.directory
    if args.action == "freeze":
        print(freeze(directory, args.prior))
    elif args.action == "register":
        print(register(directory, load(args.selection)))
    elif args.action == "rehearse":
        print(rehearse(directory, args.pin))
    elif args.action == "run":
        return run(directory, args.pin, args.tasks, directory/"first")
    else:
        return run(directory, args.pin, args.tasks, args.output, args.expect)


if __name__ == "__main__":
    raise SystemExit(main())
