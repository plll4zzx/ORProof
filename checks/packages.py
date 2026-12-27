"""Tie acceptance rows P1–P6 to actual test identities in the current run."""
from hashlib import sha256
import json
import re

from checks import reference_docs
from .trace import ROOT, Invalid

EXPECTED = {f"P{i}-{j:02}" for i, n in enumerate((10, 5, 5, 7, 7, 4), 1) for j in range(1, n+1)}
SUPPLEMENT = {"P1-10", "P2-05", "P3-05", "P4-07", "P5-07", "P6-04"}


def review(plan, registry, passed, *, current=True):
    rows = {}
    for line in plan.splitlines():
        if not re.match(r"^\|\s*P[1-6]-", line):
            continue
        key = line.split("|")[1].strip()
        if key in rows or key not in EXPECTED:
            raise Invalid("unexpected or repeated work package: "+key)
        rows[key] = line
    if set(rows) != (EXPECTED if current else EXPECTED - SUPPLEMENT) or set(registry) != EXPECTED:
        raise Invalid("work package coverage differs from the design baseline")
    evidence = {}
    successes = set(passed)
    for key, line in sorted(rows.items()):
        saved = registry[key]
        if saved["criterion"] != sha256(line.encode("utf8")).hexdigest():
            raise Invalid("review work package criterion: "+key)
        tests = saved["tests"]
        if len(set(tests)) < 2 or len(set(tests)) != len(tests):
            raise Invalid("incomplete test references: "+key)
        evidence[key] = dict(criterion=line, tests=tests, missing=sorted(set(tests)-successes))
    missing = sorted({test for entry in evidence.values() for test in entry["missing"]})
    return dict(schema="orproof.packages.v1", evidence=evidence, absent=sorted(EXPECTED-set(rows)),
                missing=missing, scope="selected_cases_only", stage_acceptance="open")


def check(passed, current, root=ROOT):
    plan = reference_docs.text(root/"docs/implementation-plan.md")
    registry = json.loads((root/"checks/packages.json").read_bytes())
    return review(plan, registry, passed, current=current)
