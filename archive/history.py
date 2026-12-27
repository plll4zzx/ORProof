"""Reverse each reviewed engineering or semantic change before applying the legacy migration chain."""
from checks.freeze import ROOT
from checks.study import PIN as CURRENT
from tests.p7.evidence import read_report, require

ENGINEERING, _ = read_report(ROOT / "tests/p7/engineering.json")
SEMANTIC, _ = read_report(ROOT / "tests/p7/semantic.json")


def engineering_inventory(files, target="u1012"):
    """Reverse reviewed deltas only, including when given the full checkout inventory."""
    previous = dict(files)
    pin = CURRENT
    require(not ENGINEERING.keys() & SEMANTIC.keys(), "/history", "duplicate revision")
    remaining = {**ENGINEERING, **SEMANTIC}
    while remaining:
        matches = [k for k, v in remaining.items() if v["after"] == pin]
        require(len(matches) == 1, "/history", "missing or ambiguous successor")
        key = matches[0]
        row = remaining.pop(key)
        for name, (before, after) in row["delta"].items():
            require(previous.pop(name, None) == after, "/history/"+name, "changed source")
            if before is not None:
                previous[name] = before
        pin = row["before"]
        if key == target:
            return previous
    raise ValueError("missing historical baseline")
