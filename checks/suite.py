"""Run one isolated unittest suite in its own import root, emitting a JSON receipt."""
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


def run(folder, pattern):
    root = Path.cwd()
    sys.path.insert(0, str(root))
    suite = unittest.defaultTestLoader.discover(folder, pattern=pattern, top_level_dir=str(root))
    return unittest.TextTestRunner(resultclass=Result).run(suite)


if __name__ == "__main__":
    with contextlib.redirect_stdout(sys.stderr):
        result = run(*sys.argv[1:])
    print(json.dumps(dict(ran=result.testsRun, passed=result.passed,
                          skipped=[(t.id(), reason) for t, reason in result.skipped],
                          errors=[(t.id(), msg) for t, msg in result.errors + result.failures],
                          unexpected=[t.id() for t in result.unexpectedSuccesses],
                          expected_failures=[t.id() for t, _ in result.expectedFailures])))
