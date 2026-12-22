"""Execute and replay finite-history policies against the original JSON model."""
from checks import freeze
from core.analysis.histories import solve
from formal import histories
from frontends import scope_proof

SCHEMA = "orproof.history-policies.v1"


def review(raw, submitted, baseline, *, saved=None, expected=None):
    return scope_proof.review(SCHEMA, solve, histories.certify, freeze.verify, raw, submitted,
                              baseline, saved=saved, expected=expected)


def summarize(result):
    proof = result["proof"]
    return dict(conclusion=proof["conclusion"], aggregation=proof["aggregation"], policies=proof["policies"],
                values=[a["value"] for a in result["answers"]])


def main(argv=None):
    return scope_proof.main(__doc__, review, summarize, argv)


if __name__ == "__main__":
    raise SystemExit(main())
