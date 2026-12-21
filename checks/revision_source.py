"""Rebuild the decision proofs for every measured edit, exclusively from pinned revision archives."""
import argparse
import json
from pathlib import Path
import subprocess

from checks import revision_archive, source_order
from checks.vector_order import THEOREMS, require
from core.math import identity
from core.problem.definedness import audit as audit_domains
from core.wire import MODULE, REPORT
from formal.kernel import valid_audit
from frontends.task import check_changes, compile_task

SCHEMA = "orproof.revision-source.v1"


def authenticate(obj, pin, schema):
    require(type(obj) is dict and type(pin) is str and obj.get("schema") == schema and
            obj.get("id") == pin == identity(schema, {k:v for k,v in obj.items() if k != "id"}),
            "receipt identity")


def compare(row, case, environment, changes, domains):
    """Compare an independently re-executed archive row to the fresh source-build audit."""
    compiled, execution, proof = row["compiled"], row["execution"], row["proof"]
    check, decision = proof["source_check"], case["decision"]
    for name in ("task", "revision", "contract", "reference"):
        require(case[name] == compiled[name+"_ref"] == proof[name], "different "+name)
    require(case["program"] == compiled["program_ref"] == execution["program"] and
            case["producer"] == proof["module"] and proof["toolchain"] == environment["lean"] and
            case["changes"] == identity("ordered-changes", changes), "different program or revision path")
    for actual, expected in ((case["inputs"], compiled["source_refs"]), (case["host_claims"], check["host_claims"]),
                             (decision["point"], proof["point"]), (decision["point"], execution["output"]["point"])):
        require(identity(SCHEMA, actual) == identity(SCHEMA, expected), "different inputs, claims or point")
    for key in ("objective", "benchmark", "optimum"):
        value = decision[key]
        require(type(value) is int and identity(SCHEMA, proof[key]) == identity(SCHEMA, dict(rat=[value,1])),
                "different "+key)
    met = decision["contract_met"]
    require(type(met) is bool and proof["status"] == ("proved" if met else "refuted") and
            execution["status"] == ("execution_checked" if met else "counterexample") and
            decision["direction"] == proof["direction"] == compiled["direction"] and
            decision["order"] == ("IsLeast" if proof["direction"] == "minimize" else "IsGreatest") and
            type(decision["decisions"]) is int and decision["decisions"] == proof["checked_points"] == len(row["order"]),
            "different decision scope or verdict")
    require(decision["domain_report"] == domains["digest"] and type(decision["sites"]) is int
            and decision["sites"] == len(domains["goals"])
            and decision["decisions"] == domains["decisions"], "different domain report")
    require(check["libraries"], "missing library identities")
    for name, digest in check["libraries"].items():
        library = environment["sources"]["ORProof."+name]
        require(library["package"] == "ORProofF0" and library["source"] == digest, "different library source")
    audit = case["axioms"]
    require(valid_audit([*proof["axioms"], *THEOREMS], audit) and
            all(audit[name] == deps for name, deps in proof["axioms"].items()), "different axiom closure")
    return dict(revision=proof["revision"], proof=proof["id"], module=case["module"],
                verdict=proof["status"], declarations=len(audit), domains=decision["domain_report"])


def review(archives, baseline):
    require(0 < len(archives) <= 8, "archive count")
    # Check every external pin and the whole workload before invoking either proof path.
    total = 0
    seen = set()
    for saved, pin in archives:
        authenticate(saved, pin, revision_archive.SCHEMA)
        require(saved["baseline"] == baseline and pin not in seen, "archive baseline or duplicate")
        seen.add(pin)
        changes = MODULE.parse(saved["inputs"]["changes"], "/changes")
        check_changes(changes)
        total += len(changes)+1
        require(changes and total <= 16 and len(saved["revisions"]) == len(changes)+1, "revision count")

    cases, entries = [], []
    for saved, pin in archives:
        archive = revision_archive.replay(saved, pin, baseline)
        inputs = archive["inputs"]
        manifest = MODULE.parse(inputs["task"], "/task")
        changes = MODULE.parse(inputs["changes"], "/changes")
        current = compile_task(None, manifest, documents=inputs["imports"])
        for i, row in enumerate(archive["revisions"]):
            if i:
                current = current.revise(changes[i-1])
            require(current.id == row["compiled"]["revision_ref"], "different embedded revision")
            cases.append((manifest, changes[:i], inputs["imports"]))
            entries.append((pin, archive["measurement"]["id"], i, row, audit_domains(current)))
    require(len(cases) == total, "missing reconstructed revision")
    built = source_order.audit(cases, baseline, embedded=True)
    authenticate(built, built["id"], source_order.SCHEMA)
    env = built["environment"]
    require(built["status"] == "kernel_checked" and env["baseline"] == baseline and
            len(built["cases"]) == total, "incomplete source review")
    links = []
    for (pin, measurement, i, row, domains), case, (_, changes, _) in zip(entries, built["cases"], cases):
        links.append(dict(archive=pin, measurement=measurement, index=i,
                          **compare(row, case, env, changes, domains)))
    body = dict(schema=SCHEMA, status="rechecked", baseline=baseline, links=links, rebuild=built,
                scope="instance_decision", local_lemmas="archive_replay_only",
                measurements="consistency_only", runtime_refinement="open", family="open",
                acceptance="open", publication="withheld")
    return dict(body, id=identity(SCHEMA, body))


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", nargs=2, action="append", metavar=("FILE","ID"), required=True)
    p.add_argument("--baseline", required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    p.add_argument("--expect")
    args = p.parse_args(argv)
    try:
        require((args.expect is not None) == (args.replay is not None), "receipt pin")
        if args.replay:
            saved = REPORT.load(args.replay, "/receipt")
            authenticate(saved, args.expect, SCHEMA)
            require(saved["baseline"] == args.baseline, "receipt baseline")
        require(len(args.archive) <= 8, "archive count")
        archives = [(REPORT.load(path, "/archive"), pin) for path, pin in args.archive]
        result = review(archives, args.baseline)
        if args.replay:
            require(identity(SCHEMA, saved) == identity(SCHEMA, result), "different rebuilt review")
        else:
            payload = REPORT.encode(result, "/receipt", newline=True)
            with args.output.open("xb") as f:
                f.write(payload)
        print(json.dumps(dict(id=result["id"], status=result["status"], rebuild=result["rebuild"]["id"],
                              verdicts=[r["verdict"] for r in result["links"]], acceptance="open")))
        return 0
    except (ImportError, KeyError, TypeError, ValueError, OSError, RuntimeError, subprocess.SubprocessError):
        print(json.dumps(dict(status="rejected", acceptance="open")))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
