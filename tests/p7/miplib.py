"""Replay the pinned MIPLIB development sample locally. Never fetch or substitute inputs."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path

from checks.freeze import verify
from core.math import Diagnostic, identity, load
from core.mps import fingerprint, parse
from formal.mps import certify
from frontends.mps import read_file, registered
from tests.p7.miplib_index import DATA, GROUPS, select
from tests.p7.sparse_rows import audit, demand, profile, read

PIN = "dc204ef5f1485eb320ceb57d144bd7438fcb5527767f2ee26d40dc6751283c3a"
REGISTRATION = "dfcaf2920bb155e27903790ea0d6ad0775b840564c697f7a73f5a16abc658198"


def inputs(directory):
    selection, files = load(DATA/"selection.json"), load(DATA/"inputs.json")
    demand(identity("miplib.registration", [selection, files]) == REGISTRATION, "registration")
    demand(select(directory) == selection, "changed structural metadata")
    rows = [row for group in GROUPS for row in selection["strata"][group]["sample"]]
    entries = files["entries"]
    demand([r["name"]+".mps.gz" for r in rows] == [e["filename"] for e in entries], "sample coverage")
    return list(zip(rows, entries))


def unpack(directory, entry):
    with (directory/entry["filename"]).open("rb") as f:
        payload = f.read(5_000_001)
    demand(len(payload) <= 5_000_000 and fingerprint(payload) == entry["gzip_sha256"], "archive digest")
    raw = gzip.decompress(payload)  # Only after checking the pre-registered compressed bytes.
    demand(len(raw) == entry["size"] and fingerprint(raw) == entry["mps_sha256"], "MPS digest")
    return raw


def control(path):
    raw, entry = registered(read_file(path))
    model = parse(raw)
    columns, bounds, rows = read(raw)
    demand(list(columns) == [v["name"] for v in model["variables"]], "column order")
    demand(all(flag and bounds[k] == ("UP", "1") for k, (_, flag) in columns.items()), "binary")
    demand(model["direction"] == "minimize" and
           all((v["lo"], v["hi"]) == (0, 1) for v in model["variables"]), "control domain")
    constraints = []
    for key, (kind, terms) in rows.items():
        coeffs = [terms.get(j, 0) for j, _ in columns.values()]
        if kind == "N":
            demand(coeffs == model["objective"] and terms[0] == model["constant"], "objective")
        else:
            constraints.append(dict(rule=key, sense={"L": "le", "G": "ge"}[kind],
                                    coefficients=coeffs, rhs=-terms[0]))
    demand(constraints == model["scenarios"][0]["rows"], "control constraints")
    result = certify(raw, witness=entry["witness"])
    demand(all(result[k] == v for k, v in entry["expected"].items()), "control receipt")
    return result


def experiment(directory, pairs):
    results, proofs = [], []
    for row, entry in pairs:
        info = dict(name=row["name"])
        results.append(info)
        try:
            raw = unpack(directory, entry)
        except (OSError, ValueError) as exc:
            info["status"] = "unavailable"
            info["reason"] = type(exc).__name__ if isinstance(exc, OSError) else str(exc)
            continue
        info["source"] = fingerprint(raw)
        try:
            receipt = certify(raw)
        except Diagnostic as exc:
            if exc.code != "E_MPS":
                raise
            info.update(status="rejected", code=exc.code, path=exc.path, reason=exc.expected)
        else:
            info.update(status="correspondence", receipt=receipt)
        stats, certificates = profile(raw, row)
        info["arithmetic"] = stats
        info["arithmetic"]["first_certificate"] = len(proofs) if certificates else None
        proofs.extend(certificates)
    return results, proofs


def check_replay(report, expected):
    demand(identity("miplib.replay", report) == identity("miplib.replay", expected), "replay mismatch")


def run(directory, pilot):
    frozen = verify(expect=PIN)
    demand(frozen["status"] == "unchanged", "protected source drift")
    pairs = inputs(directory)
    positive = control(pilot)
    results, proofs = experiment(directory, pairs)
    counts = Counter(r["status"] for r in results)
    summary = dict(selected=len(pairs), unavailable=counts["unavailable"], rejected=counts["rejected"],
                   correspondence=counts["correspondence"])
    report = dict(schema="orproof.dev.miplib.batch.v1", registration=REGISTRATION,
                  baseline=PIN, source=frozen["current"], control=positive, summary=summary,
                  results=results, scaling=audit(proofs), scope="development",
                  trust=dict(sparse_decoder="host_only", scaling="lean_rational_arithmetic",
                             optimality="open", runtime="open", unseen=False))
    report["id"] = identity("miplib.batch", report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--p0033", type=Path, required=True)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--save", type=Path)
    output.add_argument("--expect", type=Path)
    args = parser.parse_args()
    report = run(args.directory, args.p0033)
    if args.expect:
        check_replay(report, load(args.expect))
    if args.save:
        with args.save.open("x", encoding="utf8") as f:
            json.dump(report, f, indent=2)
            f.write("\n")
    print(json.dumps({k: report[k] for k in ("source", "summary", "id")}))
    return 1 if report["summary"]["unavailable"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
