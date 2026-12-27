"""Read the development ledger and bind it to the three reviewed design tables."""
import argparse
import ast
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from checks import reference_docs

ROOT = Path(__file__).resolve().parents[1]
IDS = tuple([f"R{i:02}" for i in range(1, 46)] + [f"Q{i:02}" for i in range(1, 8)])
EARLIER = set(IDS) - {f"R{i}" for i in range(38, 46)}
LOCK = "checks/requirements.lock.json"
LEDGER = "docs/development-status.md"


class Invalid(ValueError):
    pass


def table(text, name, width):
    rows = {}
    for line_no, line in enumerate(text.splitlines(), 1):
        if not re.match(r"^\|\s*[RQ]\d", line):
            continue
        cells = [v.strip() for v in line.strip().strip("|").split("|")]
        if len(cells) != width or not all(cells):
            raise Invalid(f"{name}:{line_no} invalid columns")
        for key in cells[0].split("、"):
            if key not in IDS or key in rows:
                raise Invalid(f"{name}:{line_no} unexpected or duplicate {key}")
            rows[key] = cells[1:]
    return rows


def design(root, require_current=False):
    docs = []
    for name, section in (("requirements", None), ("detailed-design", "10"), ("implementation-plan", "5")):
        path = root / "docs" / (name+".md")
        text = reference_docs.text(path)
        if section:
            parts = re.split(r"^## "+section+r"\. ", text, flags=re.M)
            if len(parts) != 2:
                raise Invalid(f"{name} missing or duplicate section {section}")
            text = re.split(r"^## ", parts[1], flags=re.M)[0]
        docs.append(table(text, name, 3))
    found = set(docs[0])
    if any(set(rows) != found for rows in docs[1:]):
        raise Invalid("requirements, detailed-design and implementation-plan cover different IDs")
    if found != set(IDS) and (require_current or found != EARLIER):
        raise Invalid("missing requirements: "+", ".join(sorted(set(IDS)-found)))
    return {key: dict(requirement=docs[0][key], design=docs[1][key], plan=docs[2][key])
            for key in IDS if key in found}


def fingerprints(rows):
    return {key: sha256(json.dumps(value, ensure_ascii=False, sort_keys=True,
                                   separators=(",", ":")).encode()).hexdigest()
            for key, value in rows.items()}


def references(root, key, field, category):
    if field == "-":
        return []
    result = []
    for item in field.split("、"):
        m = re.fullmatch(r"\[([^\]]+)\]\(\.\./([a-zA-Z0-9_./]+)\)", item)
        if not m:
            raise Invalid(f"{key} invalid reference {item}")
        label, file = m.groups()
        path = root / file
        if (not path.is_file() or root.resolve() not in path.resolve().parents
                or path.relative_to(root).as_posix() != file or ".." in path.parts):
            raise Invalid(f"{key} invalid file {file}")
        if category == "test":
            method = "test_"+label
            if not file.startswith("tests/") or not path.match("test_*.py"):
                raise Invalid(f"{key} invalid test module {file}")
            owners = [c.name for c in ast.parse(path.read_bytes()).body if isinstance(c, ast.ClassDef)
                      for fn in c.body if isinstance(fn, ast.FunctionDef) and fn.name == method]
            if len(owners) != 1:
                raise Invalid(f"{key} missing or ambiguous {file} {method}")
            result.append(file[:-3].replace("/", ".")+"."+owners[0]+"."+method)
        elif category == "lean":
            if (not file.startswith("formal/ORProof/") or not file.endswith(".lean")
                    or not re.search(r"^(?:theorem|lemma|def) "+re.escape(label)+r"(?=\s|$)",
                                     path.read_text(encoding="utf8"), re.M)):
                raise Invalid(f"{key} missing Lean declaration {file} {label}")
            result.append(dict(file=file, declaration=label))
        else:
            if not file.endswith(".py") or file.split("/")[0] not in ("orproof", "core", "frontends", "formal", "library", "legacy"):
                raise Invalid(f"{key} expected implementation source {file}")
            result.append(file)
    return result


def audit(root=ROOT, *, require_current=False):
    docs = design(root, require_current)
    lock = json.loads((root / LOCK).read_bytes())
    if set(lock) != set(IDS):
        raise Invalid("incomplete lock")
    changed = [k for k, stamp in fingerprints(docs).items() if lock[k] != stamp]
    if changed:
        raise Invalid("review changed requirements or mappings: "+", ".join(changed))
    ledger = table(reference_docs.text(root / LEDGER), LEDGER, 7)
    if tuple(ledger) != IDS:
        raise Invalid("missing or out-of-order ledger rows")
    items = {}
    for key, (title, state, modules, checks, proof, limit) in ledger.items():
        if state not in ("案例核验", "部分", "待实施"):
            raise Invalid(f"{key} unknown evidence state {state}")
        files = references(root, key, modules, "implementation")
        tests = references(root, key, checks, "test")
        lean = references(root, key, proof, "lean")
        if state == "待实施":
            if files or tests or lean:
                raise Invalid(f"{key} pending item with claimed evidence")
        elif not files or not tests:
            raise Invalid(f"{key} missing implementation or regression")
        items[key] = dict(title=title, state=state, modules=files, tests=tests, lean=lean, limit=limit,
                          source=docs.get(key))
    return dict(schema="orproof.trace.v1", baseline="current" if len(docs) == len(IDS) else "previous",
                mapped=len(docs), absent=[k for k in IDS if k not in docs],
                counts=dict(Counter(row["state"] for row in items.values())), items=items)


def main():
    sys.stdout.reconfigure(encoding="utf8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-current", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--show", choices=IDS)
    group.add_argument("--json", action="store_true")
    group.add_argument("--print-lock", action="store_true")
    args = parser.parse_args()
    try:
        if args.print_lock:
            out = fingerprints(design(ROOT, True))
        else:
            out = audit(require_current=args.require_current)
            if args.show:
                out["items"] = {args.show: out["items"][args.show]}
            elif not args.json:
                del out["items"]
        print(json.dumps(out, ensure_ascii=False, indent=2))
        return 0
    except (ValueError, OSError, SyntaxError) as exc:
        print(str(exc), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
