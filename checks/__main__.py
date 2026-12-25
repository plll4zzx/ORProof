"""Run the repository preflight without executing experiments or acceptance suites."""
import argparse
import json

from archive import catalog
from . import freeze, layout, m1, regression, trace


def preflight(expected):
    first = freeze.verify(expect=expected)
    if first["status"] != "unchanged":
        raise ValueError("source drift, inspect python -m checks.freeze")
    design = trace.audit(require_current=True)
    # Validate the live tables read by every milestone, without running their suites.
    _, registry, _ = m1.prepare(expected)
    errors = regression.check_links(freeze.ROOT)
    if errors:
        raise ValueError("broken references: " + str(errors))
    archive = catalog.verify()
    scan = layout.audit()
    indexed = set().union(*scan["topics"].values())
    missing = {n for n in scan["roles"] if n.startswith(("examples/p7/", "library/p7/"))} - indexed
    if missing:
        raise ValueError("uncategorized material: " + str(sorted(missing)))
    sources = regression.sources(freeze.ROOT)
    for item in design["items"].values():
        if not set(item["modules"]) <= sources.keys():
            raise ValueError("implementation absent from regression inventory")
    if freeze.verify(expect=expected) != first:
        raise ValueError("inventory changed during preflight")
    return dict(scope="repository_preflight", status="checked", acceptance="open",
                baseline=expected, inventory=first["current"], protected=first["protected"],
                requirements=design["mapped"], layers=len(registry["layers"]), archive=archive["counts"], aliases=len(archive["aliases"]),
                topics={k: len(v) for k, v in scan["topics"].items()}, test_consumers=sorted(scan["test_consumers"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expect", required=True, help="independently recorded baseline")
    args = parser.parse_args()
    try:
        print(json.dumps(preflight(args.expect), sort_keys=True, indent=2))
    except (OSError, ValueError, KeyError, SyntaxError) as exc:
        print(json.dumps(dict(status="invalid", reason=str(exc))))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
