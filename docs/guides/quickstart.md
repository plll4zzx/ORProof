# ORProof research preview walkthrough

> Written 2026-12-23
>
> Scope · Run the order experiment, replace an algorithm and replay an optional Lean proof.

[Home](../../README.md) · [Program sources](../../examples/p7/assembly)

To inspect a program, run `python -B -m orproof check --program examples/p7/audit/dynamic.orp --task examples/p7/audit/residual.json` from the checkout. Replace `check` with `run` to execute it or `prove` to verify the fixed instance with Lean. All three commands print the same revision ID. Only the proof establishes the optimum of 12.

For a coupled integer model, use `coupled.orp` in place of `dynamic.orp` above. Install the [backend dependency](../../requirements-backend.txt) and set up Lean before running or proving this example. The optimizer proposes a point. Lean checks the child optimum, the projection from the original model and the recovery map. See the [second example](../../examples/p7/audit/offset.orp) for a change of objective direction.

## 1. Get a first result

Extract the entire source archive or clone the repository. Open a terminal in the folder containing `README.md`, `frontends` and `examples`. Use Python 3.11. The finite experiment requires no third-party packages.

```sh
python --version
python -m frontends.experiment --case 1 1
```

On macOS or Linux, try `python3` if `python` is unavailable. On Windows, try `py -3.11`. Use the same executable throughout.

You have one stock unit and one part. A kit earns 3 points and consumes both. A single earns 1 point and consumes only stock. The optimal decision makes one kit. The first four programs find it. The last program fails to account for the stock it used.

```text
Stock a=1, parts b=1 | Best score: 3
Program    Kits  Singles  Score  Steps  Result
match         1        0      3      7  optimal
doubling      1        0      3      8  optimal
direct        1        0      3      1  optimal
limited       1        0      3      7  optimal
serial        -        -      -      7  E_INVARIANT
Finite checks only. No Lean proofs were run.
```

The experiment exits successfully when it reproduces this negative control. The dashes mean there was no valid returned decision. In [serial.orp](../../examples/p7/assembly/serial.orp), line 8 subtracts the stock and line 9 rereads it. The invariant on line 7 requires remaining stock plus kits to equal starting stock. After the first iteration the sum is zero. In [match.orp](../../examples/p7/assembly/match.orp), all right-hand sides of one update read the original state.

## 2. Reproduce the comparison

Run the full grid, then inspect the input highlighted on the [home page](../../README.md).

```sh
python -m frontends.experiment
python -m frontends.experiment --case 13 5
```

The [model](../../examples/p7/assembly/problem.json) uses stock $a$ and parts $b$. It maximizes $3x+y$ for integer kit and single counts $x,y$ in $[0,8]$, subject to $x+y\le a$ and $x\le b$. The [experiment](../../frontends/experiment.py) checks all 81 decisions per input, filters infeasible ones, and compares each algorithm's score with the largest feasible score. There are 18 possible values of each input, giving 324 inputs and 1,620 runs. The enumeration is specific to this comparison. It plays no part in the Lean proofs.

- **Passed** counts completed runs meeting their own contract. For [limited](../../examples/p7/assembly/limited.orp), the [factor-two contract](../../examples/p7/assembly/ratio.json) requires twice the returned score to cover the optimum. At $(13,5)$ its 19 points suffice because $38\ge23$.
- **Optimal** counts decisions attaining the best score. The limited program falls short on 126 inputs. The other three correct programs attain it on all 324.
- **Invariant errors** count stopped runs. The serial program scores 23 at $(13,5)$ but breaks the invariant on 181 inputs.
- **Steps** count executed ORProof instructions, including those before a failure. A single expression can do several arithmetic operations. These counts do not establish a speed advantage.

To export data, create `.tools` once if absent. It is excluded from the source audit. Keep generated files there or outside the checkout. Use a fresh CSV name each time.

```sh
python -c "from pathlib import Path; Path('.tools').mkdir(exist_ok=True)"
python -m frontends.experiment --csv .tools/orders.csv
python -m frontends.experiment --case 13 5 --json
python -m tests.p7.assembly_figure > .tools/orders.svg
```

The CSV includes the inputs, returned decision, score, optimum, instruction count, status and diagnostic for each run. Omit `--case` from the JSON command for every row. The last command regenerates the [published figure](images/assembly-grid.svg) from the same experiment. Use a UTF-8 shell for redirection.

## 3. Run Lean

A passing grid leaves infinitely many legal input pairs unchecked. To examine one algorithm on **all legal inputs**, first preview its proof plan.

```sh
python -m frontends.compose examples/p7/assembly/match-task.json --program examples/p7/assembly/direct.orp
```

Look for `StackOptimal.lean`, `execution_checked`, and `Lean family not_run`. This replaces only the algorithm. ORProof checks the original imports, constructs a new candidate in memory and binds its proof obligation to that candidate.

The following optional commands require [Lean 4.19.0](../../formal/lean-toolchain) and its bundled Lake on your PATH. Use a trusted source copy. This step compiles and executes local Lean code. Check the baseline below against a separately retained release record. It identifies the protected sources, not the ZIP file. The first build can take longer than later runs.

```sh
lean --version
lake --version
python -m checks.freeze --expect 4a9cf64995dc1d294c919dff43c6d388d8d5f144dd1fa0a271f2a90de2521801
```

Check for `status` equal to `unchanged`. If you skipped the export step, create `.tools` now. Choose an unused report path.

```sh
python -c "from pathlib import Path; Path('.tools').mkdir(exist_ok=True)"
python -m frontends.compose examples/p7/assembly/match-task.json --program examples/p7/assembly/direct.orp --prove 4a9cf64995dc1d294c919dff43c6d388d8d5f144dd1fa0a271f2a90de2521801 --report .tools/direct.json
```

Expect `Lean family proved`, `Instance proof proved` and `cold check identical_single_file`. These distinguish the theorem about the typed program, the sample proof and agreement with a fresh reconstruction. Save the printed **Digest** separately from the report.

### 3.1 Replay the report

Replace `SAVED_DIGEST` with the value you retained. Use the original inputs, report and toolchain. A valid replay prints `Replayed`. You can additionally require a reviewed plan by passing `--plan` with the earlier `Plan` value.

```sh
python -m frontends.compose examples/p7/assembly/match-task.json --program examples/p7/assembly/direct.orp --prove 4a9cf64995dc1d294c919dff43c6d388d8d5f144dd1fa0a271f2a90de2521801 --report .tools/direct.json --expect SAVED_DIGEST
```

Changing the original task, candidate, evidence or expected digest invalidates replay. On another platform, generate a fresh report and retain its own digest. Do not derive the expected digest from a report you are trying to verify.

### 3.2 Check the other programs

Use the same proof command without `--report` or `--expect`. Keep the baseline unchanged and substitute the task and optional program from this table. All paths below are relative to `examples/p7/`. Omit `--program` when the table says “default”.

Table 3-2-1. Proof outcomes for the bundled tasks.

| Task | Program | Proof entry | Typed program family |
| --- | --- | --- | --- |
| assembly/match-task.json | default | ScalarWhile | Optimal |
| assembly/match-task.json | assembly/doubling.orp | ScalarWhile | Optimal |
| assembly/match-task.json | assembly/direct.orp | StackOptimal | Optimal |
| assembly/limited-task.json | default | ScalarRatio | Factor two |
| assembly/match-task.json | assembly/serial.orp | ScalarWhile | Open |
| staffing/task.json | default | StackOptimal | Minimum cost |
| secondary/task.json | default | StackRatio | Factor two against an upper bound |

An open proof alone does not show that the program is wrong. The finite counterexample at $(1,1)$ independently demonstrates the serial bug. To see the effect of a stricter contract, run the capped program under the original optimality requirement. Expect `counterexample` and exit code 2.

```sh
python -m frontends.compose examples/p7/assembly/match-task.json --program examples/p7/assembly/limited.orp
```

### 3.3 Prove a family without writing Lean

With the Lean toolchain ready, try the [capacity program](../../examples/p7/audit/quantified.orp). Its first six lines define a set of positions, an indexed function, a relation and two quantified lemmas.

```sh
python -B -m orproof prove --program examples/p7/audit/quantified.orp \
  --problem examples/step_capacity.json --contract examples/contracts/family_optimal.json \
  --analysis examples/analysis/increments.json
```

The expected result is `family_checked`. Replace the program with `examples/program/obligations/guard.orp` to see a failure. Inspect `feedback.json` in the printed directory. At capacity 2 the loop needs an increment of 1, but line 7 requires at least 2. Run the original command with `--previous` followed by the failed run's directory to compare incremental and cold proofs.

## 4. Change the algorithm

Copy [doubling.orp](../../examples/p7/assembly/doubling.orp) to `.tools/trial.orp` and change `state width = 1` to `state width = 2`. Preserve the original file and its task.

```sh
python -m frontends.compose examples/p7/assembly/match-task.json --program .tools/trial.orp --prove 4a9cf64995dc1d294c919dff43c6d388d8d5f144dd1fa0a271f2a90de2521801
```

The sample still earns 23 points. Its instruction count drops from 12 to 10. You should get a new obligation and the same `ScalarWhile.lean` entry. For this supported change, no new Python checker, Lean lemma or proof configuration is needed. The loop author still specifies the invariants and decreasing measure.

The [staffing task](../../examples/p7/staffing/task.json) changes the objective to minimizing staffing and shortage costs. It uses the same [proof components](../../library/p7/ScalarKit.json). This illustrates reuse across objectives within the supported fragment. It does not establish coverage of arbitrary new models.

### 4.1 Check two loops and a conditional branch

Try [AssembleThenFill](../../examples/p7/assembly/staged.orp) under the original contract. The first loop makes kits in pairs when possible. The second fills the remaining orders with singles. The same command can check another model in the same run.

```sh
python -m frontends.compose examples/p7/assembly/match-task.json --program examples/p7/assembly/staged.orp --also examples/p7/sequence/cut-task.json --prove 4a9cf64995dc1d294c919dff43c6d388d8d5f144dd1fa0a271f2a90de2521801 --report .tools/stages.json
```

Look for `StackSequence.lean` and a separate family result for each task. Substitutions apply only to the first task. The second task can reuse the audited library while Lean checks its own program and obligations afresh. A new process reconstructs both results without this cache. Keep the batch digest and replay in the same order.

With `--json`, compare `items[].counts.steps` for execution and `items[].verification` for proof work. The latter counts checked modules, source bytes and local goals. These figures do not measure elapsed time. Each top-level loop needs an invariant and a decreasing measure. Nested loops remain outside this strategy.

## 5. Troubleshooting

- **No module named frontends** usually means the terminal is outside the extracted source root. Enter the directory containing `frontends/experiment.py`.
- **Source drift** can come from reports saved in the source tree or local edits. Inspect `changed`, `deleted` and `prohibited`. Keep experiments under `.tools` and verify a clean copy before trusting proofs.
- **Report already exists** means the path is in use. Replay with the independently saved digest or choose a new path.
- **Missing Lean or Lake** only affects proofs. The experiment and plan preview work with Python alone.
- **Exit codes** for a valid `compose` invocation are 0 for success at the requested level, 1 for setup or evidence errors, and 2 for a failed sample, counterexample or requested proof left open. Argument parsing can also return 2.

The automatic strategies cover a restricted set of deterministic integer programs. Proofs concern the typed stack semantics. Parsing, elaboration and the Python interpreter's all-input correspondence remain outside this proof. A passing preview does not certify the full implementation.

## 6. Inspect the M3 ablation study

The [retained report](../../tests/p7/receipts/m3-matrix.json) contains 36 runs. Each public problem uses one contract across three algorithm groups and four configurations. To export all rows, use Python 3.11 with `psutil` installed. Choose a new output path.

```sh
python -m tests.p7.matrix_results tests/p7/receipts/m3-matrix.json --expect 4a9cf64995dc1d294c919dff43c6d388d8d5f144dd1fa0a271f2a90de2521801 --output results.csv
```

Filter on `control=full`. The original, parameter-only and structural groups met the requested guarantees on one, two and three tasks respectively. On the two tasks where tuning and structural edits both succeeded, they tied on cost and execution steps. The additional success came from [sourcing](../../examples/p7/session/sourcing.json), where a retrieved scan found a solution costing 12 and Lean checked a matching lower bound. With retrieval disabled, the best feasible candidate cost 15 and missed the guarantee.

A blank `best_verified_cost` means the guarantee was not established. Keep these rows in the denominator. The CSV summarizes saved observations. To rerun Lean on a trusted POSIX machine, follow the [matrix instructions](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent.md#163-%E4%BB%A5%E7%9B%B8%E5%90%8C%E9%A2%84%E7%AE%97%E6%AF%94%E8%BE%83%E7%AE%97%E6%B3%95%E4%B8%8E%E4%B8%89%E9%A1%B9%E6%B6%88%E8%9E%8D). These are public development examples. Timing and sampled memory depend on the machine.
