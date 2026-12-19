"""Check an abstract rule, optionally with a concrete operation table."""
import argparse
import json
import subprocess
import sys

from core.math import Diagnostic, load
from core.math.structure import declare_structure, declare_rule
from formal.structures import check_rule


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("structure")
    parser.add_argument("theorem")
    parser.add_argument("--instance")
    args = parser.parse_args()
    try:
        structure = declare_structure(load(args.structure))
        rule = declare_rule(structure, load(args.theorem))
        instance = structure.bind(load(args.instance)) if args.instance else None
        result = check_rule(rule, instance)
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, RuntimeError, UnicodeError, subprocess.TimeoutExpired) as exc:
        result = dict(status="environment_error", diagnostic=dict(reason=str(exc)))
    print(json.dumps(result, indent=2))
    return int(result["status"] not in ("conditional", "instantiated"))


if __name__ == "__main__":
    sys.exit(main())
