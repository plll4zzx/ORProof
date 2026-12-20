"""Run one isolated unittest suite in its own import root, emitting a JSON receipt."""
import argparse
import contextlib
import json
from pathlib import Path
import sys
import unittest


class Result(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.passed = []

    def addSuccess(self, case):
        self.passed.append(case.id())
        super().addSuccess(case)


def cases(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from cases(item)
        else:
            yield item


def run(folder, pattern, module=None, inventory=False):
    root = Path.cwd()
    sys.path.insert(0, str(root))
    loader = unittest.defaultTestLoader
    if module:
        suite = loader.loadTestsFromName(module)
    else:
        suite = loader.discover(folder, pattern=pattern, top_level_dir=str(root))
    if inventory:
        if loader.errors:
            raise ValueError("\n".join(loader.errors))
        modules = {}
        for case in cases(suite):
            modules.setdefault(type(case).__module__, []).append(case.id())
        return modules
    return unittest.TextTestRunner(resultclass=Result).run(suite)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder")
    parser.add_argument("pattern")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inventory", action="store_true")
    mode.add_argument("--module")
    args = parser.parse_args()
    with contextlib.redirect_stdout(sys.stderr):
        result = run(**vars(args))
    if args.inventory:
        print(json.dumps(result))
        sys.exit(0)
    print(json.dumps(dict(ran=result.testsRun, passed=result.passed,
                          skipped=[(t.id(), reason) for t, reason in result.skipped],
                          errors=[(t.id(), msg) for t, msg in result.errors + result.failures],
                          unexpected=[t.id() for t in result.unexpectedSuccesses],
                          expected_failures=[t.id() for t, _ in result.expectedFailures])))
