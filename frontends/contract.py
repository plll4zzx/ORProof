"""Compare explicit exits with an independently supplied host contract."""
import argparse
import json
import sys

from core.contracts import check_exit, check_preconditions, declare_contract
from core.math import Diagnostic, SEMANTICS, load
from core.problem import declare


def inspect(problem, spec, inputs, exits, requires, limit=100000):
    instances = tuple(problem.bind(data) for data in inputs)
    family = isinstance(spec, dict) and spec.get("scope") == "family"
    contract = declare_contract(problem, spec, () if family else instances)
    if len(instances) != len(exits):
        raise Diagnostic("E_COVERAGE", "/exits", len(instances), len(exits))
    pre = check_preconditions(contract, requires, samples=instances if family else ())
    rows = [check_exit(contract, i, e, limit=limit) for i, e in zip(instances, exits)]
    states = {row["status"] for row in rows} | {pre["status"]}
    status = next((s for s in ("refuted", "blocked", "unknown", "open", "partial_checked") if s in states),
                  "examples_only" if family else "exits_checked")
    return dict(semantics=SEMANTICS, contract=contract.id, subject=problem.id, scope=contract.scope,
                status=status, preconditions=pre, exits=rows, program_correctness="open")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("contract")
    parser.add_argument("--data", action="append", default=[])
    parser.add_argument("--exit", action="append", default=[])
    parser.add_argument("--requires", help="JSON array of additional program preconditions")
    parser.add_argument("--limit", type=int, default=100000)
    args = parser.parse_args()
    try:
        result = inspect(declare(load(args.problem)), load(args.contract),
                         list(map(load, args.data)), list(map(load, args.exit)),
                         load(args.requires) if args.requires else [], args.limit)
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_FILE", reason=str(exc)))
    print(json.dumps(result, indent=2))
    return int(result["status"] != "exits_checked")


if __name__ == "__main__":
    sys.exit(main())
