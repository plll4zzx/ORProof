"""Search a typed catalog. Replay only host-selected mathematical checks."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from core.knowledge import Catalog
from core.math import Diagnostic, fields, load
from formal.capacity import verify
from library.allocation.data import snapshot
from library.allocation.model import formulate
from library.capacity import Capacity

LIBRARY = Path(__file__).resolve().parents[1] / "library/catalog.json"


def _ready(matches, ref, conclusion):
    return next((m for m in matches if m["entry"] == ref and m["status"] == "requires_replay"
                 and m["conclusion"] == list(conclusion) and not m["dependencies"]), None)


def capacity_query(catalog, selection, replay=False):
    matches = catalog.search(selection.facts(), selection.goal())
    result = dict(mode="backward", goal=selection.goal(), facts=selection.facts(), matches=matches)
    if any(m["entry"] == "aggregate_capacity@1" and m["status"] == "proposal_only" for m in matches):
        result["method"] = selection.propose()
    if replay:
        match = _ready(matches, "reserve_floor@1", selection.goal())
        if not match or match["theorem_ref"] != "reserveFloor" or match["kind"] != "lemma":
            raise Diagnostic("E_REPLAY", "/goal", "available reserve floor rule", "blocked")
        # Never dispatch a catalog string as code or accept a user-supplied proof status.
        check = verify(selection)
        result["replay"] = dict(check, entry=match["entry"], revision=match["revision"])
    return result


def network_query(catalog, model, replay=False):
    network = model.network
    facts = [("transshipment", network.id)]
    if not sum(network.supply):
        facts.append(("balanced", network.id))
    if all(a.cost >= 0 for a in network.arcs):
        facts.append(("nonnegative_costs", network.id))
    matches = catalog.search(facts)
    result = dict(mode="forward", facts=facts, matches=matches)
    if replay:
        match = _ready(matches, "residual_flow@1", ("solve", network.id, "minimize"))
        if not match or match["kind"] != "algorithm":
            raise Diagnostic("E_REPLAY", "/goal", "available integral flow algorithm", "blocked")
        candidate = model.candidate()
        result["replay"] = dict(entry=match["entry"], revision=match["revision"],
                                candidate=candidate, result=model.replay(candidate))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", help="Search only. External catalogs cannot activate replay.")
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--query", help="JSON {facts, goal}; null goal searches forward")
    choice.add_argument("--task", help="allocation task; omit --group for algorithm search")
    choice.add_argument("--capacity", help="independent service network")
    parser.add_argument("--case")
    parser.add_argument("--group", nargs="+")
    parser.add_argument("--withdraw", action="append", default=[])
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    try:
        if args.verify and (args.catalog or args.query):
            raise Diagnostic("E_REPLAY", "/query", "host-derived facts and catalog", "search only")
        catalog = Catalog(load(args.catalog or LIBRARY), args.withdraw)
        if args.query:
            query = load(args.query)
            fields(query, "/query", ("facts", "goal"))
            result = dict(matches=catalog.search(query["facts"], query["goal"]))
        elif args.task:
            s = snapshot(load(args.task), args.case)
            if args.group:
                result = capacity_query(catalog, Capacity.from_snapshot(s).select(args.group), args.verify)
            else:
                result = network_query(catalog, formulate(s)[1], args.verify)
        else:
            selection = Capacity.read(load(args.capacity)).select(args.group)
            result = capacity_query(catalog, selection, args.verify)
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RuntimeError, subprocess.TimeoutExpired) as exc:
        result = dict(status="environment_error", diagnostic=dict(reason=str(exc)))
    print(json.dumps(result, indent=2))
    return int("diagnostic" in result or result.get("replay", {}).get("status", "kernel_checked")
               != "kernel_checked")


if __name__ == "__main__":
    sys.exit(main())
