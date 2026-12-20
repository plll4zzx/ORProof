"""External witness to the order of a modular regression. Contains no raw test logs."""
import argparse
import json
import os
from pathlib import Path
import re
from secrets import token_hex

from checks.trace import Invalid
from core.math import identity
from core.wire import FRAME

SCHEMA = "orproof.regression-audit.v1"
REPORT = "orproof.regression.v2"


def _check(ok, message):
    if not ok:
        raise Invalid(message)


def _binding(actor, run):
    _check(type(actor) is str and re.fullmatch("[0-9a-f]{64}", actor), "invalid runner identifier")
    _check(type(run) is str and re.fullmatch("[0-9a-f]{32}", run), "invalid regression run")
    return dict(schema=SCHEMA, runner=actor, run=run)


def _record(index, previous, action, unit, data):
    # Never publish exception strings, paths, arbitrary module input or solver output.
    event = dict(sequence=index, previous=previous, action=action, unit=unit,
                 evidence=identity(SCHEMA+".evidence", data))
    if action == "begin":
        event["binding"] = data
    return _encode(event)


def _encode(event):
    head = identity(SCHEMA, event)
    line = json.dumps(dict(event, head=head), sort_keys=True, separators=(",", ":"))+"\n"
    return head, line.encode("ascii")


def _scope(report):
    keys = ("schema","audit","python","platform","freeze","sources","lean_pin","z3",
            "trace","required_tests")
    return {k: report[k] for k in keys}


class Journal:
    """Exclusive creation, durable prefix and a head to be kept outside the worker."""
    def __init__(self, path, actor):
        self.binding = _binding(actor, token_hex(16))
        self.path = Path(path)
        self.head = identity(SCHEMA+".root", self.binding)
        self.count = 0

    def __enter__(self):
        self.file = self.path.open("xb")
        return self

    def __exit__(self, *args):
        self.file.close()

    def record(self, action, unit, data):
        head, line = _record(self.count+1, self.head, action, unit, data)
        self.file.write(line)
        self.file.flush()
        os.fsync(self.file.fileno())
        self.count += 1
        self.head = head

    def bind(self, report):
        self.record("scope", "regression", _scope(report))


def _expected(report):
    """Rebuild each successful event from the aggregate, never trust journal claims."""
    yield "begin", "regression", report["audit"]
    yield "scope", "regression", _scope(report)
    passed = report["suites"]["main"]["passed"]
    offset = 0
    for module, cases in report["discovered"].items():
        size = len(cases)
        part = passed[offset:offset+size]
        _check(size and len(part) == size and set(part) == set(cases), "module results out of order")
        offset += size
        yield "start", module, cases
        yield "ok", module, [0, dict(ran=size, passed=part, skipped=[], errors=[],
                                     unexpected=[], expected_failures=[])]
    _check(offset == len(passed) and offset > 0, "incomplete module sequence")
    for key in ("legacy", "f0"):
        yield "start", key, None
        yield "ok", key, [0, report["suites"][key]]
    for name in ("prefix", "broken"):
        yield "start", "receipt."+name, None
        yield "ok", "receipt."+name, report["reports"][name]
    yield "complete", "regression", report


def verify(report, path, expected):
    """Require an externally pinned tail and the exact bytes of every event."""
    _check(report.get("schema") == REPORT and report.get("status") == "passed"
           and report.get("errors") == [] and "running_module" not in report, "incomplete audited run")
    binding = report["audit"]
    _check(binding == _binding(binding["runner"], binding["run"]), "invalid regression binding")
    head = identity(SCHEMA+".root", binding)
    with Path(path).open("rb") as stream:
        for index, (action, unit, data) in enumerate(_expected(report), 1):
            head, line = _record(index, head, action, unit, data)
            _check(stream.read(len(line)) == line, f"regression audit event {index}")
        _check(stream.read(1) == b"", "unexpected regression audit suffix")
    _check(head == expected, "regression audit head")
    return dict(head=head, events=index, runner=binding["runner"], run=binding["run"],
                scope="externally_pinned_record_consistency")


def review(path, expected, actor):
    """Check a failed or complete journal without access to private test output."""
    pending = outcome = head = None
    completed, failed, seen = [], [], set()
    scoped = False
    with Path(path).open("rb") as stream:
        for index, raw in enumerate(iter(lambda: stream.readline(4097), b""), 1):
            _check(len(raw) <= 4096 and index <= 100000, "audit input limit")
            event = FRAME.parse(raw.decode("ascii"), "/audit")
            _check(type(event) is dict, "audit event")
            if index == 1:
                binding = event.get("binding")
                _check(type(binding) is dict and binding == _binding(actor,binding.get("run")),
                       "audit runner")
                head = identity(SCHEMA+".root",binding)
                head, line = _record(1,head,"begin","regression",binding)
                _check(line == raw, "audit identity")
                continue
            action, unit, evidence = event.get("action"), event.get("unit"), event.get("evidence")
            _check(type(evidence) is str and re.fullmatch("[0-9a-f]{64}",evidence)
                   and type(unit) is str and type(action) is str, "audit shape")
            head, line = _encode(dict(sequence=index, previous=head, action=action,
                                      unit=unit, evidence=evidence))
            _check(line == raw, "audit chain")
            if outcome:
                _check(outcome != "unpublished" and action == "unpublished" and unit == "regression",
                       "unexpected event after regression")
                outcome = action
            elif action in ("complete","aborted") and unit == "regression":
                if action == "complete":
                    _check(scoped and not pending and not failed and len(completed)>4 and
                           completed[-4:]==["legacy","f0","receipt.prefix","receipt.broken"],
                           "unfinished regression")
                outcome = action
            elif action == "scope":
                _check(index == 2 and unit == "regression", "audit scope")
                scoped = True
            elif action == "start":
                _check(scoped and not pending and unit not in seen and
                       (unit in ("legacy","f0","receipt.prefix","receipt.broken") or
                        re.fullmatch(r"tests(?:\.[a-zA-Z_]\w*)+",unit)), "invalid start")
                pending = unit
                seen.add(unit)
            else:
                _check(action in ("ok","failed") and unit == pending, "unmatched result")
                if action == "failed":
                    failed.append(unit)
                completed.append(unit)
                pending = None
    _check(outcome and head == expected, "incomplete or unpinned audit")
    return dict(status="intact",outcome=outcome,events=index,failed=failed,interrupted=pending,
                last_finished=completed[-1] if completed else None,acceptance="open")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path",type=Path)
    parser.add_argument("--head",required=True)
    parser.add_argument("--runner-id",required=True)
    args = parser.parse_args(argv)
    try:
        result = review(args.path,args.head,args.runner_id)
    except (OSError,ValueError,TypeError):
        print(json.dumps(dict(status="rejected",acceptance="open")))
        return 2
    print(json.dumps(result))
    return int(result["outcome"]!="complete")


if __name__ == "__main__":
    raise SystemExit(main())
