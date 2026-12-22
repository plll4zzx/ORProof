"""Certify capacity and cost cuts for a binary master and integral shipping recourse."""
from checks import freeze
from core.analysis.decomposition import solve
from formal import decomposition
from frontends import scope_proof

SCHEMA = "orproof.decomposition.v1"


def review(raw, submitted, baseline, *, saved=None, expected=None):
    return scope_proof.review(SCHEMA, solve, decomposition.certify, freeze.verify, raw, submitted,
                              baseline, saved=saved, expected=expected)


def summarize(result):
    proof = result["proof"]
    answer = result["answers"][0]
    return dict(conclusion=proof["conclusion"], cuts=len(answer["cuts"]), value=answer["value"],
                candidate_claim=proof["candidate_claim"], candidate_value=proof["candidate_value"])


def main(argv=None):
    return scope_proof.main(__doc__, review, summarize, argv)


if __name__ == "__main__":
    raise SystemExit(main())
