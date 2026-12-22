"""Certify or replay a stage policy and its recovery from the original recurrence."""
from checks import freeze
from core.analysis.bellman import solve
from formal import bellman
from frontends import scope_proof

SCHEMA = "orproof.bellman.v1"


def review(raw, submitted, baseline, *, saved=None, expected=None):
    return scope_proof.review(SCHEMA, solve, bellman.certify, freeze.verify, raw, submitted,
                              baseline, saved=saved, expected=expected)


def summarize(result):
    proof = result["proof"]
    answer = result["answers"][0]
    return dict(conclusion=proof["conclusion"], direction=proof["direction"], stages=proof["stages"],
                transitions=proof["transitions"], value=answer["value"], actions=[e["action"] for e in answer["path"]])


def main(argv=None):
    return scope_proof.main(__doc__, review, summarize, argv)


if __name__ == "__main__":
    raise SystemExit(main())
