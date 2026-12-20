"""Audit the mathematical premises of a frozen face trial without changing the study."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory

from core.backends.discrete import observe_solves
from core.math import Diagnostic, fields, identity
from core.synthesis.branch_policy import require
from formal import face_link, kernel
from formal.branch_cache import IMPORTS
from frontends.branch_trial import pinned, same, save
from frontends.face_trial import FaceHost, PLAN, REPORT, register
from frontends.mps import read_file, record, registered

SCHEMA = "orproof.face-link.v1"


class LinkedHost(FaceHost):
    """Check the candidate against its parent proof *before* replaying the edit."""

    def __init__(self, *args, **kwargs):
        self.links = {}
        super().__init__(*args, **kwargs)

    def next(self, reply):
        choice = super().next(reply)
        if choice and "equality" in choice["reason"]:
            key = identity("face.selection", [choice["reason"]["binding"], choice["edit"]])
            if key not in self.links:
                self.links[key] = face_link.certify(self._raw, self._recipe, self._state.current, choice, reply)
        return choice


def audit(plan, raw, recipe, report, *, previous=None):
    same(plan, register(plan["parent"], raw, recipe, replay=True), "/registration")
    fields(report, "/report", ("schema", "pin", "trace", "observations"))
    same([report["schema"], report["pin"]], [REPORT, identity(PLAN, plan)], "/scope")
    with TemporaryDirectory() as tmp, observe_solves() as calls:
        host = LinkedHost(plan, raw, recipe, Path(tmp)/"independent.sqlite")
        host.replay(report["trace"])
        same(calls, [], "/replay/backend")
        links = list(host.links.values())
    require(bool(links), "E_EMPTY", "/history", "at least one conditional split", "absent")
    sources = ["formal/ORProof/"+n+".lean" for n in (*IMPORTS, "Face", "FaceLink")]
    sources += ["formal/face_link.py", "frontends/face_link.py"]
    versions = {s: kernel.digest((kernel.ROOT.parent/s).read_text(encoding="utf8")) for s in sources}
    result = dict(schema=SCHEMA, status="checked", registration=report["pin"], source=plan["parent"]["source"],
                  trace=identity("face.trace", report["trace"]), solver_calls=0, versions=versions, links=links,
                  verified=["branch_task_and_prices", "row_and_endpoint_forms", "unrounded_objective_gap",
                            "conditional_coordinates", "integer_contact_excluded"],
                  assumptions=["host_input_and_journal_binding", "Lean_input_decoders", "module_generation"],
                  open=["relaxation_attainment", "strategy_quality", "execution_refinement", "release"])
    result["id"] = identity(SCHEMA, result)
    if previous is not None:
        same(previous, result, "/face-link/replay")
    return result


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("--source", type=Path)
    source.add_argument("--p0033", type=Path)
    p.add_argument("--plan", type=Path)
    p.add_argument("--registration", required=True, type=Path)
    p.add_argument("--pin", required=True)
    p.add_argument("--report", required=True, type=Path)
    p.add_argument("--expect-report", required=True)
    out = p.add_mutually_exclusive_group()
    out.add_argument("--save", type=Path)
    out.add_argument("--replay", type=Path)
    args = p.parse_args(argv)
    try:
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        recipe = read_file(args.plan) if args.plan else None
        result = audit(pinned(args.registration, args.pin, PLAN), raw, recipe,
                       pinned(args.report, args.expect_report, REPORT), previous=record(args.replay))
        if args.save:
            save(args.save, result)
        summary = [dict(path=t["path"], column=t["edit"]["column"], coordinates=len(t["coordinates"]),
                        declarations=len(t["axioms"])) for t in result["links"]]
        print(json.dumps(dict(result, links=summary, versions=list(result["versions"]))))
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (TimeoutExpired, RuntimeError, OSError, ValueError, TypeError, IndexError, KeyError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
