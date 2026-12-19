"""Prove an executable Lean export and compare its observations with Python runs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

from core.math import Diagnostic, load, loads
from core.program import SCHEMA, lower
from formal import scalar_export
from formal.refinement import UNSAVED, inspect
from library import move_export
from .analysis import inputs
from .program import TEXT
from .program_text import parse

ADAPTERS = {"scalar": scalar_export, "move-first": move_export}


def command(args):
    task, _ = inputs(args.problem, args.contract, args.analysis, [])
    instances = [load(path) for path in args.data]
    source = Path(args.program).read_bytes()
    text = source.decode("utf8")
    raw = parse(text)[0] if args.dialect == TEXT else loads(text)
    program = lower(task.contract.problem, raw)
    origin = dict(dialect=args.dialect, sha256=sha256(source).hexdigest(), program=program.id,
                  parser=sha256(Path(__file__).with_name("program_text.py").read_bytes()).hexdigest()
                  if args.dialect == TEXT else None, translation="trusted")
    supplied = Path(args.check_export).read_bytes() if args.check_export else None
    saved = load(args.replay) if args.replay else UNSAVED
    result = inspect(ADAPTERS[args.rule], program, task, origin=origin, instances=instances,
                     supplied=supplied, saved=saved, fuel=args.fuel, limit=args.limit)
    if args.write_export and result["export"]["refinement"] == "proved":
        with Path(args.write_export).open("xb") as f:
            f.write(result["export"]["source"].encode("utf8"))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("problem", "contract", "analysis", "program"):
        parser.add_argument(key)
    parser.add_argument("--rule", choices=tuple(ADAPTERS), required=True)
    parser.add_argument("--dialect", choices=(SCHEMA, TEXT), default=TEXT)
    parser.add_argument("--data", action="append", default=[])
    parser.add_argument("--fuel", type=int, default=100000)
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--replay", help="Compare a saved audit after independent reconstruction")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write-export", help="Create a new Lean source file after verification")
    group.add_argument("--check-export", help="Compare external bytes without executing them")
    try:
        result = command(parser.parse_args())
    except Diagnostic as exc:
        result = dict(status="blocked" if exc.code == "E_ENCODING" else "invalid", diagnostic=exc.record())
    except (OSError, UnicodeError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_FILE", reason=str(exc)))
    except RecursionError:
        result = dict(status="invalid", diagnostic=dict(code="E_DEPTH", reason="nesting limit"))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result["status"] != "kernel_export_checked" or
               result.get("replay", {}).get("status", "matched") != "matched")


if __name__ == "__main__":
    sys.exit(main())
