"""Render E2 rows from saved measurements. No proof decisions are made here."""
from collections import Counter
import json
from pathlib import Path
import sys

folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "results"


def rows(name):
    return [json.loads(line) for line in (folder / (name + ".jsonl")).read_text().splitlines()]


def indexed(name):
    data = rows(name)
    result = {r["tag"]: r for r in data}
    assert len(result) == len(data)
    return result


def mark(a):
    if a["status"] == "accepted":
        assert a["audited"] == a["expected"] and not a["errors"]
        return "A"
    if any("timeout" in line for line in a["errors"]):
        return "U"
    if a["status"] == "open":
        return "O"
    raise ValueError(a)


data, prefix, full = map(indexed, ("finite", "prefix", "lean"))
baseline = {"K0", "S0", "V0"}
assert set(prefix) == set(full) == set(data) | baseline and len(data) == 20
assert all(mark(dataset[k]) == "A" for k in baseline for dataset in (prefix, full))
print(r"\newcommand{\mutationrows}{%")
totals = Counter()
for tag, r in data.items():
    g = Counter(r["grid"])
    preferred = Counter(r["preferred"])
    n = {"K": 780, "S": 341, "V": 76}[tag[0]]
    assert set(g) <= {"counterexample", "execution_error", "instance_checked"}
    assert g.total() == preferred.total() == n
    assert len(r["panels"]) == len(r["checked_panels"]) == 10
    assert g["instance_checked"] + r["all_only"] == preferred["execution_checked"]
    raw, checked = [sum(v > 0 for v in r[k]) for k in ("panels", "checked_panels")]
    local, family = mark(prefix[tag]), mark(full[tag])
    label = r["prior"]
    totals.update(g)
    totals.update({label: 1, label + "_ex": int(r["example_diff"]),
                   label + "_diff": raw, label + "_checked": checked,
                   label + "_prefix_" + local: 1, label + "_full_" + family: 1,
                   "extra": r["all_only"]})
    cells = [tag, label, int(r["example_diff"]), raw, checked, g["counterexample"],
             g["execution_error"], r["all_only"], local, family]
    print(" & ".join(map(str, cells)) + r"\\")
print("}")
print(json.dumps(totals, sort_keys=True), file=sys.stderr)
