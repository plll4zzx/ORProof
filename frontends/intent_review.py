"""Replay a synthetic allocation rule review against an independently retained host book."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from core.intent import audit, inventory, omitted_witness, require
from core.math import Diagnostic, identity
from core.wire import MODULE, REPORT
from library.allocation.data import snapshot
from library.allocation.model import formulate

SCHEMA = "orproof.allocation-rule-review.v1"
ROOT = Path(__file__).resolve().parents[1]


def sources(document, caption):
    """Only read the host-supplied file. The task's references are never opened."""
    path = document.resolve(strict=True)
    require(path.is_relative_to(ROOT/"docs") and path.suffix == ".md", "E_SCOPE", "/document")
    return statements(MODULE.read(path, "/document"), path.relative_to(ROOT).as_posix(), caption)


def statements(raw, reference, caption):
    """Read a bounded table from supplied text. References are labels only."""
    text = MODULE.text(raw.encode("utf8"), "/document").replace("\r\n", "\n")
    digest = sha256(text.encode()).hexdigest()
    lines = text.splitlines()
    starts = [i for i, line in enumerate(lines) if line.startswith(caption+". ")]
    require(len(starts) == 1, "E_SOURCE", "/caption")
    start = starts[0]+2
    require(len(lines) > start+2 and lines[start].startswith("| ") and
            lines[start+1].startswith("| ---"), "E_SOURCE", "/table")
    ref = reference+"#"+caption
    rows = {}
    for line in lines[start+2:]:
        if not line.strip():
            break
        columns = line.split("|")
        require(len(columns) >= 5 and not columns[0] and not columns[-1] and
                all(v.strip() for v in columns[1:-1]), "E_SOURCE", "/table")
        key = columns[1].split()[0]
        require(key not in rows, "E_DUPLICATE", "/table")
        rows[key] = dict(reference=ref, document=digest, statement=line)
    return rows


def evaluate(spec, case, statements, book=None, expected=None, *, saved=None):
    state = snapshot(spec, case)
    require(spec["provenance"]["kind"] == "synthetic", "E_SCOPE", "/provenance")
    forms, exact, relaxed = formulate(state)
    root = exact.form.root
    if book is None:
        require(expected is None and saved is None, "E_SCOPE", "/review")
        return inventory(root, statements)
    report = audit(root, statements, forms.values(), book, expected)
    candidate = relaxed.candidate() if saved is None else saved.get("candidate")
    checked = relaxed.replay(candidate)
    witness = None
    if "recovery" in checked:
        witness = omitted_witness(root, relaxed.form, checked["recovery"]["point"])
    report.update(schema=SCHEMA, case=case, candidate=candidate, witness=witness,
                  purchase_pending=state.proposal, original_status=checked["original_status"])
    return dict(report, id=identity(SCHEMA, report))


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("task", type=Path)
    p.add_argument("--case", required=True)
    p.add_argument("--document", type=Path, required=True)
    p.add_argument("--caption", required=True)
    p.add_argument("--review", type=Path)
    p.add_argument("--expect-review")
    p.add_argument("--expect")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--inventory", action="store_true")
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    args = p.parse_args(argv)
    try:
        require((args.review is not None) == (args.expect_review is not None) == (not args.inventory)
                and (args.expect is not None) == (args.replay is not None), "E_SCOPE", "/mode")
        saved = REPORT.load(args.replay, "/receipt") if args.replay else None
        require(not args.replay or type(saved) is dict, "E_EVIDENCE", "/receipt")
        spec = MODULE.load(args.task, "/task")
        book = MODULE.load(args.review, "/review") if args.review else None
        require(args.inventory or type(book) is dict, "E_TYPE", "/review")
        report = evaluate(spec, args.case, sources(args.document, args.caption), book,
                          args.expect_review, saved=saved)
        if args.inventory:
            print(json.dumps(dict(subject=report["id"], clauses={k: v["id"] for k, v in report["rules"].items()},
                                  release="withheld")))
            return 0
        if args.replay:
            require(args.expect == report["id"] and identity(SCHEMA, report) == identity(SCHEMA, saved),
                    "E_EVIDENCE", "/receipt")
        else:
            payload = REPORT.encode(report, "/receipt", newline=True)
            with args.output.open("xb") as out:
                out.write(payload)
        print(json.dumps({k: report[k] for k in ("id", "case", "pending", "declined", "original_status",
                                                 "authority", "release", "acceptance")}))
        return 0
    except (ValueError, TypeError, KeyError, UnicodeError, RecursionError, OSError) as exc:
        print(json.dumps(dict(status="rejected", code=exc.code if isinstance(exc, Diagnostic) else "E_INPUT")))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
