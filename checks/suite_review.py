"""Collect scoped observations only after verifying both M1 suite receipts."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re

from . import (admission_review, archive_review, isolation_review, model_review,
               proof_review, redaction_review, scenario_review)
from .acceptance import candidate, decision, migration
from .acceptance.oracle import require

PROBES = {key:module for module in (proof_review,scenario_review,model_review,isolation_review,
                                   admission_review,redaction_review,archive_review) for key in module.COUNT}
COMMAND = "python -B -X utf8 -m checks.suite_review"
SCHEMA = "orproof.m1-suite-review.v1"


def checker(key):
    pins = [candidate.checker_digest()]
    for path in (__file__,PROBES[key].__file__):
        pins.append(sha256(Path(path).read_bytes().replace(b"\r\n",b"\n")).hexdigest())
    return sha256("".join(pins).encode()).hexdigest()


def verify(key,data,binding,names):
    probe = PROBES[key]
    require(data["schema"]==SCHEMA and data["control"]==key and data["commit"]==binding["commit"]==migration.CLIENT_FIX
            and data["version"]==binding["version"] and data["version"]["baseline"]==migration.PINS[migration.CLIENT_FIX]
            and data["receipt"]==binding["receipt"] and re.fullmatch("[0-9a-f]{64}",data["receipt"])
            and data["command"]==COMMAND and data["scope"]==probe.SCOPE[key] and data["checker"]==checker(key)
            and data["acceptance"]=="open" and datetime.fromisoformat(data["timestamp"]).tzinfo is not None,
            key+" scope")
    require(len(set(names))==len(names)==probe.COUNT[key] and data["tests"]==dict.fromkeys(names,"passed"),
            key+" tests")
    probe.verify(data)


def collect(suite,controls):
    with candidate.checkout(migration.CLIENT_FIX) as root:
        source = candidate.inspect_candidate(root,client_repair=suite)
        binding = decision.binding(source)
        for key in controls:
            probe = PROBES[key]
            names = source["safety"][key]["tests"]
            # Separate scratch trees keep probes from affecting one another.
            with candidate.checkout(source["commit"]) as clean:
                row = dict(schema=SCHEMA,control=key,commit=source["commit"],version=source["version"],
                           receipt=source["receipt"],command=COMMAND,scope=probe.SCOPE[key],checker=checker(key),
                           timestamp=datetime.now(timezone.utc).isoformat(),acceptance="open",
                           tests={name:source["tests"][name] for name in names},**probe.probe(clean,key))
            verify(key,row,binding,names)
            yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite",nargs=2,metavar=("DIR","COMBINE_DIGEST"),required=True)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--only",nargs="+",choices=sorted(PROBES))
    args = parser.parse_args()
    args.output.mkdir(exist_ok=False)
    for row in collect(args.suite,dict.fromkeys(args.only or sorted(PROBES))):
        key = row["control"]
        raw = (json.dumps(row,sort_keys=True,indent=2,allow_nan=False)+"\n").encode()
        with (args.output/(key+".json")).open("xb") as f:
            f.write(raw)
        print(json.dumps(dict(commit=row["commit"],sha256=sha256(raw).hexdigest(),control=key,
                              status="PASSED",acceptance="open")),flush=True)


if __name__=="__main__":
    main()
