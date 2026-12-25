# ORProof

**Does your optimization algorithm still meet its guarantee after a rewrite?**

ORProof is a research language for people and agents developing optimization algorithms. Keep the model and its mathematical contract fixed, swap the algorithm, and check the result. For supported programs, Lean can also prove the guarantee for every legal input.

**v0.2.0-alpha** · [English walkthrough](docs/guides/quickstart.md) · [中文入门](docs/guides/compose.md) · [Design and status 中文](docs/README.md)

## Check your own program

Use `python -B -m orproof --help` for the public language commands. Try the [allocation program](examples/p7/audit/dynamic.orp) with Python 3.11 from the repository root.

```sh
python -B -m orproof check --program examples/p7/audit/dynamic.orp --task examples/p7/audit/residual.json
```

This checks the program against the supplied task. See the [walkthrough](docs/guides/quickstart.md) for execution and proof, or the [maintenance guide](docs/guides/maintenance.md) for repository checks and replay commands.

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

Table 2-1. Each program ran on the same 324 inputs. Lean results come from a separate [proof run](docs/guides/quickstart.md#3-run-lean).

| Program | Change | Contract met | Optimal score | Lean result for all legal inputs |
| --- | --- | ---: | ---: | --- |
| [match](examples/p7/assembly/match.orp) | Fixed batches | 324 | 324 | Optimal |
| [doubling](examples/p7/assembly/doubling.orp) | Double the batch size | 324 | 324 | Optimal |
| [direct](examples/p7/assembly/direct.orp) | Closed form | 324 | 324 | Optimal |
| [limited](examples/p7/assembly/limited.orp) | Cap singles at four | 324 | 198 | Factor two |
| [serial](examples/p7/assembly/serial.orp) | Split one update | 143 | 143 | Unproved |

![Two input grids. The split update fails on 181 inputs. The capped program misses the optimum on 126 inputs.](docs/guides/images/assembly-grid.svg)

Fig. 2-1. Each square represents one input. The outlined sample hides the update bug. On the right, every orange square still satisfies the weaker contract, which requires at least half the optimal score.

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

## 4. Research scope

The automatic proof path targets deterministic integer programs with straight-line code or consecutive top-level scalar loops, including conditional branches inside loops. Authors supply loop invariants and a decreasing measure. Lean checks the typed stack program. Parsing, elaboration and the correspondence with the Python interpreter still have trust assumptions. This research preview is unsuitable for production decisions.

- [Another experiment](docs/guides/preview.md) compares three ways to use spare capacity. Run `python -m frontends.demo` for the English output.
- [Project overview](ORProof.md), [agent guide](docs/guides/agent.md) and [development ledger](docs/development-status.md) are in Chinese. M1 and M2 remain open.
- [Historical Windows setup](docs/guides/commands.md#11-在新电脑恢复工作区) and [handoff notes](AGENTS.md) cover the original acceptance environment.
