"""Verify archived bytes in place using the same text normalization as checks.freeze."""
from collections import Counter
import json

from checks import freeze


def verify(root=freeze.ROOT):
    registry = json.loads((root/"archive/registry.json").read_bytes())
    files, _ = freeze.inventory(root)
    artifacts = registry["artifacts"]
    expected = {name for name in files if name.startswith(("checks/acceptance/evidence/", "tests/p7/receipts/"))
                or (name.startswith("tests/p7/") and name.endswith(".lock.json"))}
    if expected != artifacts.keys():
        raise ValueError("archive membership changed: " + str(sorted(expected ^ artifacts.keys())))
    for name, entry in artifacts.items():
        if files.get(name) != entry["digest"]:
            raise ValueError("changed archived file: " + name)
        if entry["kind"] == "baseline":
            saved = json.loads((root/name).read_bytes())
            if saved["id"] != entry["pin"] or freeze._stamp(saved["files"]) != entry["pin"]:
                raise ValueError("invalid historical identity: " + name)
    return dict(counts=Counter(row["kind"] for row in artifacts.values()), aliases=registry["aliases"])


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
