# ![ORProof](docs/guides/images/orproof.svg)

**A research language for optimization algorithms with machine-checkable guarantees**

[中文](README.zh-CN.md) · [Quick start](docs/guides/quickstart.md) · [Technical report](paper/README.md) · [Release notes](RELEASE.md)

**v0.3.0-alpha candidate** · Research preview · Independent evaluation pending

Use the optional [ORProof Agent](https://github.com/plll4zzx/ORProof-Agent) preview to check a fixed integer instance, run a candidate, and replay a Lean proof through a local MCP server or the Codex plugin.

An algorithm can return the optimal answer on a benchmark and still lose inventory on a smaller order. ORProof lets people and agents keep the original model and its guarantee fixed, change the algorithm, and inspect which proof obligation breaks.

The agent proposes a model, algorithm and proof. ORProof tracks inputs and revisions, executes the program and generates obligations. A solver can supply a candidate. Lean checks the mathematical claims for supported fragments. A successful run on one input and a theorem about every legal input have different evidence requirements.

![An agent returns a sample answer, adds ORProof, revises the algorithm after a counterexample and delivers a checked proof](docs/guides/images/agent-comparison.gif)

Fig. 1-1-1. Both workflows score 23 on the sample. What does ORProof add?

The agent first runs the [original algorithm](examples/p7/assembly/serial.orp) on one order. With ORProof in the loop, a test with one stock unit and one part catches lost inventory. The agent combines the updates. The [revised program](examples/p7/assembly/match.orp) scores 3 on the small order. Lean separately verifies optimality for all legal inputs of the typed program.

This walkthrough assumes a sample-only first run. It does not measure agent success rates. [Replay the example](#1-find-a-bug-with-one-command) · [Measurements](#2-compare-five-programs) · [Static workflow](#4-research-scope)

## 1. Find a bug with one command

Download and extract the source or clone the repository. From its root, run this with **Python 3.11**. The experiment uses only the standard library. No solver, Lean installation, or network access is required.

```sh
python -m frontends.experiment
```

If your Python 3.11 executable is called `python3` or `py -3.11`, use that in place of `python`.

A kit uses one stock unit and one part, earning 3 points. A single uses one stock unit, earning 1 point. You can sell up to eight of each. **With 13 stock units and 5 parts, even the broken program earns the best score of 23.** Try the same programs on a smaller order.

```sh
python -m frontends.experiment --case 13 5
python -m frontends.experiment --case 1 1
```

The second command reports `E_INVARIANT` for [serial](examples/p7/assembly/serial.orp). It subtracts stock first, then reads the **new** stock to decide how many kits it made. With one of each item, it consumes the stock but records zero kits. [match](examples/p7/assembly/match.orp) reads both quantities before updating either one.

## 2. Compare five programs

![Optimal, suboptimal within the contract, and contract violations for all five algorithms](docs/guides/images/algorithm-results.svg)

Fig. 2-1-1. The capped algorithm met the contract but missed the optimum on 126 inputs. The split update violated the contract on 181.

Table 2-1-1. Each program ran on the same 324 inputs. Lean results come from a separate [proof run](docs/guides/quickstart.md#3-run-lean).

| Program | Change | Contract met | Optimal score | Lean result for all legal inputs |
| --- | --- | ---: | ---: | --- |
| [match](examples/p7/assembly/match.orp) | Fixed batches | 324 | 324 | Optimal |
| [doubling](examples/p7/assembly/doubling.orp) | Double the batch size | 324 | 324 | Optimal |
| [direct](examples/p7/assembly/direct.orp) | Closed form | 324 | 324 | Optimal |
| [limited](examples/p7/assembly/limited.orp) | Cap singles at four | 324 | 198 | Factor two |
| [serial](examples/p7/assembly/serial.orp) | Split one update | 143 | 143 | Unproved |

![Two input grids. The split update fails on 181 inputs. The capped program misses the optimum on 126 inputs.](docs/guides/images/assembly-grid.svg)

Fig. 2-1-2. Each square represents one input. The outlined sample hides the update bug. On the right, every orange square still satisfies the weaker contract, which requires at least half the optimal score.

The experiment enumerates all 81 candidate decisions per input. It compares solution quality and detects broken invariants. It does not measure solver speed. [Inspect the method and export every row](docs/guides/quickstart.md#2-reproduce-the-comparison).

## 3. Replace the algorithm

The [closed-form program](examples/p7/assembly/direct.orp) fills kits first and uses the remaining stock for singles.

```text
program v1

algorithm DirectAllocation() implements host
  return x = min(8, min(a, b)), y = min(8, a - min(8, min(a, b)))
```

```sh
python -m frontends.compose examples/p7/assembly/match-task.json --program examples/p7/assembly/direct.orp
```

Look for `"x": 5` and `"y": 8`. The command selects a proof strategy from the program structure and contract. `Lean family not_run` means you checked the sample only. [Run Lean, edit the algorithm, and replay a proof](docs/guides/quickstart.md#3-run-lean) without adding a Python checker for the new algorithm.

Use `python -B -m orproof --help` for the public language commands. Try the [allocation program](examples/p7/audit/dynamic.orp) with Python 3.11 from the repository root.

```sh
python -B -m orproof check --program examples/p7/audit/dynamic.orp --task examples/p7/audit/residual.json
```

This checks the program against the supplied task. See the [walkthrough](docs/guides/quickstart.md) for execution and proof,.

## 4. Research scope

![Model, agent design, ORProof obligations and Lean verification with a revision loop](docs/guides/images/proof-flow.svg)

Fig. 4-1-1. When proof obligations remain open, revise the algorithm or proof while keeping the model and guarantee fixed.

The automatic proof path targets deterministic integer programs with straight-line code or consecutive top-level scalar loops, including conditional branches inside loops. Authors supply loop invariants and a decreasing measure. Lean checks the typed stack program. Parsing, elaboration and the correspondence with the Python interpreter still have trust assumptions. This research preview is unsuitable for production decisions.

- Run `python -m frontends.demo` to compare three ways to use spare capacity.

### 4.1 Four colors work. Why can’t three?

Two MIPLIB edge-coloring models have 36,864 and 73,728 binary variables. We select the same 12 edges in both and check 21 pairs of conflicting edges against each matrix. If these 12 edges need four colors, so does the whole graph.

![Three colors clash at vertex 0. Recoloring edge 0–7 with a fourth color resolves the clash.](docs/guides/images/obstruction.svg)

Fig. 4-1-2. The left assignment works if one conflict is omitted. The right shows a local repair. The upper bound for each full model comes from checking its public MIPLIB solution row by row.

[One Lean-checked proof](examples/p7/miplib/FourResources.orp) rules out **every** three-color assignment under those premises. The matrix-to-theorem translation is checked at runtime and remains outside the kernel proof. After [setup](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent.md#1756-%E4%BB%8E%E5%9B%9B%E8%89%B2%E8%A7%A3%E5%88%B0%E4%B8%8B%E7%95%8C%E8%AF%81%E6%98%8E), run the proof and counterexample offline, then download and check one full model.

```bash
python -B -m tests.p7.assignment_demo proof --out .tools/colors-proof
python -B -m tests.p7.assignment_demo chromaticindex512-7 --download --out .tools/colors-512
```

On the Hard instance `nursesched-medium-hint03`, the Lean kernel checked **66 ≤ optimum ≤ 115** on the full normalized model. The [pricing certificate](examples/p7/miplib/pricing-refined.json) improves on the [earlier lower bound of 62](examples/p7/miplib/rounding.json). [Replay the bound](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent.md#17613-%E9%87%8D%E6%94%BE%E5%A4%9A%E5%B1%82%E4%B8%8B%E7%95%8C%E5%92%8C%E5%B1%80%E9%83%A8%E5%88%86%E7%A6%BB%E5%AE%9E%E9%AA%8C) with the original input and candidate. The remaining gap is 49. The mapping from raw MPS to the normalized model still relies on runtime checks.

For `markshare2`, only a feasible point of value 1 has been checked. These public examples do not establish that other agents cannot solve or prove them.

## 5. Reproduce the research

- [Check a small integer MPS from source bytes to optimality in Lean](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent.md#1758-%E4%BB%8E%E5%8E%9F%E5%A7%8B%E5%AD%97%E8%8A%82%E8%AF%81%E6%98%8E%E6%9C%80%E4%BC%98%E6%80%A7)
- [Technical report and measurements](paper/README.md) include a standalone Lean proof, mutation experiments and failure records. Use the historical snapshot specified there for replication.
- [Public comparisons](https://github.com/plll4zzx/ORProof/blob/develop/docs/implementation-plan.md#1139-%E5%85%AB%E4%B8%AA%E5%85%AC%E5%BC%80%E5%AE%9E%E4%BE%8B%E7%9A%84%E5%88%86%E7%BB%84%E5%A4%8D%E6%A0%B8) cover eight LLM4MIP instances. Public examples stay separate from unseen evaluations.
- For `dfn-bwin-DBE`, an exact feasibility check on a reconstructed point returned 73,623.79. A tree calculation gave the same value. The [conditional theorem](library/p7/TreeCover.lean) still needs a verified connection to the MPS input and computed table. Instance optimality remains open.
- [Replay instructions](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent.md) cover model digests, optional data and rejection cases. Obtain benchmark data separately. Record the commit, toolchain, input digest and verification scope with each result.

## 6. Work with the project

The [development branch](https://github.com/plll4zzx/ORProof/tree/develop) contains the [research roadmap](https://github.com/plll4zzx/ORProof/blob/develop/docs/implementation-plan.md) and [evidence ledger](https://github.com/plll4zzx/ORProof/blob/develop/docs/development-status.md).

[Download the standalone logo](docs/guides/images/orproof-mark.svg). Read [Contributing](https://github.com/plll4zzx/ORProof/blob/develop/CONTRIBUTING.md) and [Security](SECURITY.md). To cite a result, use [CITATION.cff](CITATION.cff) and include the exact commit and experiment identifier.

Original ORProof software is available under [MIT](LICENSE). See [scope and exclusions](RELEASE.md#3-license-and-external-material).
