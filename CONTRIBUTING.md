# Contributing to ORProof

## 1. Start from main

Use a short-lived feature or fix branch. Keep exploratory experiments separate. Read the [handoff](docs/guides/handoff.md) and [design](docs/architecture.md). Preserve frozen revisions, failed evidence and the original task.

## 2. Submit a reproducible change

Run the quick checks from a clean checkout with Python 3.11.

```sh
python -B -m frontends.experiment --case 1 1
python -B -m unittest tests.test_p7_experiment
python -B -m checks.trace --require-current
```

For protected files, review the diff and follow the [baseline migration history](docs/legacy/README.md). Include both a passing example and a rejected mutation. Run the affected suites and [replay procedure](docs/guides/maintenance.md). Disclose missing data, timeouts and skipped checks.

Open a pull request with the task, mathematical claim, assumptions, test commands and observed scope. Keep benchmark archives, credentials and local caches outside the repository. Follow the [security guidance](SECURITY.md) for sensitive reports.
