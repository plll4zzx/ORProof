"""Render work from a pinned checks.m2 report. This view never issues a verdict."""
import argparse
import csv
from pathlib import Path
import sys

from checks import m1, m2
from core.math import load
from formal.changes import choice


def rows(report):
    for name, record in sorted(report["evidence"]["records"].items()):
        sample = choice(record)
        totals = sample["cost"]["total"]
        edge = report["evidence"]["changes"].get(name)
        row = dict(case=name, parent=m2.EDGES.get(name, ""), change=edge["change"] if edge else "",
                   selected=sample["verdict"], all_permitted=record["verdict"],
                   steps=totals["steps"], writes=totals["writes"], reads=totals["reads"])
        for mode in ("warm", "cold"):
            work = report[mode][name]
            for key in ("reused", "rechecked", "modules"):
                row[mode+"_"+key] = len(work[key])
            row[mode+"_declarations"] = sum(len(m["declarations"]) for m in work["modules"])
        yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--expect", required=True)
    parser.add_argument("--digest", required=True)
    args = parser.parse_args()
    report = load(args.report)
    m2.check_saved(report, m1.prepare(args.expect)[0], args.digest)
    records = list(rows(report))
    writer = csv.DictWriter(sys.stdout, fieldnames=list(records[0]))
    writer.writeheader()
    writer.writerows(records)


if __name__ == "__main__":
    main()
