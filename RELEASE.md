# ORProof v0.3.0-alpha

**Release candidate for research use.** This snapshot brings the M4.16 development line, technical report and integration proposal together on `main`. The candidate does not carry forward a release verdict from earlier commits.

## 1. What to try

Run the [order experiment](README.md#1-find-a-bug-with-one-command), compare the five implementations and replay a family proof with the [walkthrough](docs/guides/quickstart.md). The language now supports selected structured objects, folds and inductive proofs. The [network example](library/p7/TreeCover.lean) separates a conditional cost lower bound from a computed tree price.

## 2. Evidence and limitations

The [paper snapshot](paper/README.md) comes from `970aa73`. Its measurements belong to the original study. The [integration proposal](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent-integration-plan.md) comes from `5d49219` and describes future work. The separate session budget experiment remains outside this release.

Use a fresh checkout for the [baseline checks](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/handoff.md). The [ledger](https://github.com/plll4zzx/ORProof/blob/develop/docs/development-status.md) records the tested revisions. Public MIPLIB experiments are development controls. End-to-end optimality, independent unseen evaluations and full release acceptance remain open.

## 3. License and external material

The [MIT license](LICENSE) covers original ORProof software and its accompanying software documentation. The report and research artifacts under `paper/` are separate and are excluded from that license grant. Existing third-party terms remain in force. No license to external benchmarks, solution files, solver packages or cited publications is granted here.

Obtain [MIPLIB data](https://miplib.zib.de/) and [LLM4MIP material](https://llm4mip.github.io/) from their publishers under the applicable terms. The repository includes input identifiers and evidence archives for replay. Do not infer redistribution rights from a digest or a link.
