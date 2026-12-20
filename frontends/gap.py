"""Search an immutable ratio task and check the original guarantee in Lean."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.math import Diagnostic, load
from formal.gap import prove


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task",type=Path)
    parser.add_argument("--budget",type=int,default=64,help="maximum graph rule attempts, including the seed")
    parser.add_argument("--actions",type=Path,help="JSON array of edits on the host parent, in priority order")
    parser.add_argument("--withdraw",nargs="+",default=[],help="disable these graph rules and recheck")
    parser.add_argument("--replay",type=Path,help="compare to a fresh run with the same options")
    args = parser.parse_args(argv)
    try:
        options = dict(budget=args.budget,withdraw=args.withdraw)
        if args.actions:
            actions = load(args.actions)
            if type(actions) is not list:
                raise Diagnostic("E_TYPE","/actions","array",actions)
            options["actions"] = actions
        if args.replay:
            options["replay"] = load(args.replay)
        result = prove(load(args.task),**options)
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected",diagnostic=exc.record())))
        return 1
    except (OSError,ValueError,RuntimeError,TimeoutExpired) as exc:
        print(json.dumps(dict(status="open",error=str(exc))))
        return 2
    print(json.dumps(result,sort_keys=True))
    return 0 if result["status"]=="proved" else 2


if __name__ == "__main__":
    raise SystemExit(main())
