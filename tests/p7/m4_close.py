"""Development only. Freeze candidate ORProof policies before opening comparison tasks."""
import argparse
from hashlib import sha256
from pathlib import Path
from secrets import token_hex
from subprocess import TimeoutExpired

from checks import freeze
from formal import kernel
from tests.p7 import m4_challenge, m4_control as ctl, m4_discovery as search, m4_scale
from tests.p7.m4_symbolic import encode
from tests.p7.research_matrix import check, save
from tests.p7.unweighted import PIN

SCHEMA = "orproof.m4.control.v1"


def dense(n):
    """No fixed columns, all rows touch every variable. Deliberately symmetric."""
    model = m4_scale.draw(n, 501)[0]
    for variable in model["variables"]:
        variable["hi"] = 100000
    rows = [dict(rule=f"r{i}", coefficients=[1+int(j == i) for j in range(n)],
                 sense="ge", rhs=n+1) for i in range(n)]
    return dict(model, objective=[1]*n, scenarios=[dict(name="shared", rows=rows)])


def inventory():
    audited = freeze.verify(expect=PIN)
    check(audited["status"] == "unchanged", "protected source drift")
    return audited["current"]


def trial(model, ratio, source, out):
    out.mkdir()
    (out/"policy.orp").write_text(source, encoding="utf8")
    policy = ctl.compile_policy(source)
    program, task = policy
    result = dict(program=program.id, task=task.id, family_theorem="open",
                  control_goals=program.obligations(task))
    try:
        history, calls = ctl.propose(model, policy)
        save(out/"execution.json", dict(history=history, calls=calls))
        result.update(edits=len(history)-1, moves=[c["move"] for c in calls],
                      cost=history[-1]["cost"], execution=ctl.identity(SCHEMA, [history, calls]))
        result["attempts"] = []
        for tactic in (m4_challenge.TACTICS if len(model["variables"]) <= 6 else ("prices",)):
            code, names = ctl.generate(model, ratio, policy, history, calls, tactic)
            (out/f"{tactic}.lean").write_text(code, encoding="utf8")
            attempt = dict(method=tactic, proof=kernel.digest(code), status="timeout")
            result["attempts"].append(attempt)
            status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
            (out/f"{tactic}.log").write_text(log, encoding="utf8")
            attempt.update(status=status)
            result.update(status=status, proof=attempt["proof"], axioms=axioms, declarations=names)
            if not (tactic == "omega" and status == "open" and "omega could not prove the goal" in log):
                break
    except (ValueError, TimeoutExpired) as error:
        result.update(status="timeout" if isinstance(error, TimeoutExpired) else "open",
                      reason=str(error))
    save(out/"report.json", result)
    return {k:v for k,v in result.items() if k not in ("control_goals","axioms","declarations")}


def cases(seed):
    for key in ctl.m4_transfer.CASES:
        yield "public", key, (ctl.m4_transfer.PUBLIC/f"{key}.json").read_bytes()
    for n in (12, 32, 64):
        for j, m in enumerate([*m4_scale.draw(n, 501), dense(n)]):
            yield "scale", f"wide{n}_{j}", encode(dict(model=m, ratio=1))
    for i in range(6):
        yield "holdout", f"transfer{i}", m4_challenge.draw(seed, 3+i%3) if i < 3 else search.grouped(seed, i)


def study(out, seed=None):
    out.mkdir(parents=True)
    version = inventory()
    toolchain = m4_challenge.build()
    kernel.lake(kernel.ROOT, "build", "ORProof.SymbolicMap").check_returncode()
    training = list(search.training())
    seen = set(m4_challenge.policy()["training"])
    for raw in training:
        seen.add(ctl.family(ctl.loads(raw.decode())["model"]))
    rows = search.search(training)
    indices = search.finalists(rows)
    sources = dict(zip(("pressure", "gap", "adaptive"), (rows[i]["source"] for i in indices)))
    scan = (ctl.SOURCE/"scan.orp").read_text()
    plan = dict(schema=SCHEMA, baseline=PIN, inventory=version, lean=toolchain, finalists=indices,
                search=rows, scan=scan, training=[sha256(t).hexdigest() for t in training],
                exposure=sorted(seen), acceptance="open", classification="development")
    save(out/"plan.json", plan)
    seed = token_hex(16) if seed is None else seed
    jobs = list(cases(seed))
    commits = [sha256(raw).hexdigest() for _,_,raw in jobs]
    save(out/"inputs.json", dict(plan=ctl.identity(SCHEMA, plan), seed=seed, inputs=commits))
    results = []
    for (group, key, raw), digest in zip(jobs, commits, strict=True):
        path = out/key
        path.mkdir()
        (path/"input.json").write_bytes(raw)
        arms = dict(sources, scan=scan) if group == "public" else sources
        row = dict(group=group, key=key, digest=digest, expected=list(arms), arms={})
        results.append(row)
        try:
            model, ratio, family = ctl.admit(raw, digest, seen if group == "holdout" else set())
        except ValueError as error:
            row.update(status="rejected", reason=str(error))
        else:
            seen.add(family)
            row.update(family=family, status="admitted")
            for name, source in arms.items():
                row["arms"][name] = trial(model, ratio, source, path/name)
        save(path/"results.json", row)
        print(key, {k:(v["status"], v.get("edits")) for k,v in row["arms"].items()}, flush=True)
    check(inventory() == version, "source drift during experiment")
    expected = sum(len(r["expected"]) for r in results)
    proved = sum(v["status"] == "accepted" for r in results for v in r["arms"].values())
    report = dict(plan=ctl.identity(SCHEMA, plan), seed=seed, exposure=sorted(seen), rows=results,
                  expected=expected, proved=proved, acceptance="open", classification="development")
    save(out/"report.json", report)
    print(ctl.identity(SCHEMA, report), proved, expected)
    return proved == expected


def single(out, path, digest, source, prior=()):
    """Replay one editable policy against a committed input, without a novelty claim."""
    out.mkdir(parents=True)
    version = inventory()
    program = source.read_text(encoding="utf8")
    seen = set()
    for report, pin in prior:
        previous = ctl.load(report)
        check(ctl.identity(SCHEMA, previous) == pin, "exposure history mismatch")
        seen.update(previous["exposure"])
    save(out/"plan.json", dict(inventory=version, baseline=PIN, expected=digest,
                               policy=kernel.digest(program), exposure=sorted(seen)))
    raw = path.read_bytes()
    (out/"input.json").write_bytes(raw)
    report = dict(inventory=version, digest=digest, policy=kernel.digest(program),
                  classification="development", acceptance="open")
    try:
        model, ratio, key = ctl.admit(raw, digest, seen)
    except ValueError as error:
        report.update(status="rejected", reason=str(error))
    else:
        report.update(family=key, lean=m4_challenge.build())
        kernel.lake(kernel.ROOT, "build", "ORProof.SymbolicMap").check_returncode()
        report.update(trial(model, ratio, program, out/"run"))
    check(inventory() == version, "source drift during experiment")
    report.update(exposure=sorted(seen))
    save(out/"report.json", report)
    print(ctl.identity(SCHEMA, report), report["status"])
    return report["status"] == "accepted"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seed", help="Replay an earlier development draw")
    parser.add_argument("--input", type=Path)
    parser.add_argument("--digest")
    parser.add_argument("--program", type=Path)
    parser.add_argument("--prior", nargs=2, action="append", default=[])
    args = parser.parse_args()
    if args.input or args.program or args.digest or args.prior:
        if not (args.input and args.digest and args.program) or args.seed is not None:
            parser.error("provide --input, --digest and --program together without --seed")
        ok = single(args.output, args.input, args.digest, args.program, args.prior)
    else:
        ok = study(args.output, args.seed)
    raise SystemExit(0 if ok else 2)
