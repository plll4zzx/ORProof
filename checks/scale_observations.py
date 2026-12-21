"""Replay only the registered portfolio archive. Starting a new search is an error."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from unittest.mock import patch


def observe():
    from core.math import Diagnostic, load
    from library.allocation import replication, study
    plan = load("examples/portfolio/repeated.json")
    saved = load("examples/portfolio/repeated-results.json")
    with patch.object(study,"run",side_effect=AssertionError):
        result = replication.repeated(plan,saved)
        errors = []
        for mode in ("missing","substitution","tolerance","budget"):
            bad, changed = deepcopy(saved),deepcopy(plan)
            if mode=="missing":
                bad["runs"].pop()
            elif mode=="substitution":
                bad["runs"][0] = bad["runs"][1]
            elif mode=="tolerance":
                changed["quality"]["tolerance"]["rat"][0] += 1
            else:
                changed["budget"]["wall_ms"] += 1
            try:
                replication.repeated(changed,bad)
            except Diagnostic as e:
                errors.append([mode,e.code,e.path])
            else:
                raise ValueError("altered comparison admitted")
    return dict(digest=result["digest"],schedule=result["manifest"]["id"],environment=result["environment"],
                errors=errors,admitted=result["summary"]["admitted"],calibrated=result["summary"]["calibrated"],
                trials=result["summary"]["trials"],timeouts=sum(r["outcome"]=="timeout" for r in result["rows"]))


if __name__ == "__main__":
    sys.path.insert(0,str(Path.cwd()))
    print(json.dumps(observe()))
