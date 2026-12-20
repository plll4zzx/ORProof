# ORProof 程序定理、可执行导出与运行证据

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P3-03 的标量循环与双机调度。说明如何核验 Lean 导出函数、对照 Python 运行以及在实现变化后独立重放。对应[详细设计第 2.4 节和第 5 节](../../detailed-design.md)。

## 1. 一份程序可以得到哪些结论

[标量循环](loop-proofs.md)和[首件移位](move-first.md)都在宿主契约中量化所有合法动作。导出时固定一个策略，按候选编号递增枚举，在合法候选中选评分最小的动作，同分保留最先出现的候选。Lean 核验该可执行函数沿合法轨迹终止并交付满足原后置条件的结果。Python 解释器用同一输入独立运行，核对动作顺序、每段循环的循环头访问次数和最终决策。

Table 1-1-1. 各层证据与适用范围。

| 报告字段 | 核验对象 | 生效条件 |
| --- | --- | --- |
| `source` | 源码字节、方言、解析器与核心程序身份 | 当前前端翻译依赖信任 |
| `proof.receipt.abstract` | 问题、程序、契约、量词、计算模型与语义版本 | 与具体 Python 解释器独立 |
| `proof.receipt.backend` | 完整根定理类型、证明图、目标源码、Lean 版本与公理 | 宿主重新生成并调用 Lean 核验 |
| `export` | 导出模块、输入输出布局、选择器、对应定理与库版本 | 文件字节一致且 `checkedExport` 通过公理审计 |
| `python` | Python 版本、解释器及所依赖核心模块的摘要、默认策略 | 标明差分证据，族细化保持 `open` |
| `samples` | 输入适用性、原始运行、两个执行结果及不一致字段 | 只覆盖对应实例和运行 |

源文本到核心程序、核心程序到 Lean 的翻译仍受信任。`export.refinement=proved` 只对所列 Lean 定义有效。Lean 编译器产生的机器码、Python 解释器的族细化、算法类成员资格与实际耗时均未证明。

## 2. 生成并重放

从项目根目录运行以下 PowerShell 命令。使用[固定的 Lean 工具链](../../../formal/lean-toolchain)。`--write-export` 只创建新文件，`--check-export` 逐字节比较外部文件，核验器始终执行由当前程序重新生成的代码。

```powershell
$work = New-Item -ItemType Directory -Path (Join-Path ([System.IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString()))
$module = Join-Path $work.FullName "Export.lean"
$archive = Join-Path $work.FullName "receipt.json"
$case = @("examples/two_machines.json", "examples/analysis/b01.json", "examples/analysis/offline.json", "examples/program/move_first.orp", "--rule", "move-first", "--data", "examples/analysis/bad_order.json")
$json = python -B -m frontends.refinement @case --write-export $module
[System.IO.File]::WriteAllLines($archive, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
$r = python -B -m frontends.refinement @case --check-export $module --replay $archive | ConvertFrom-Json
$r.status
$r.replay
$r.proof.receipt
$r.export.refinement
$r.samples[0].lean_observation
$r.samples[0].python_observation
$r.python.refinement
```

正常情况下，`status` 为 `kernel_export_checked`，`replay.status` 为 `matched`。输入 $[1,1,2]$ 的第三件作业先放到机器 0，两个单位作业都交给机器 1。动作顺序为 $[0,1,1]$，按原编号输出的指派为 $[1,1,0]$。两个向量的含义不同，必须分别比较。

标量程序可直接核验任意容量下的导出定理。可重复使用 `--data` 添加实例，不提供数据时不执行差分比较。

```powershell
python -B -m frontends.refinement examples/step_capacity.json examples/contracts/family_optimal.json examples/analysis/increments.json examples/program/increments.orp --rule scalar
```

### 2.1 替换导出文件

在同一 PowerShell 会话中继续执行以下检查。仅向刚生成的临时文件追加一行。

```powershell
[System.IO.File]::AppendAllText($module, "#check Nat")
$changed = python -B -m frontends.refinement @case --check-export $module --replay $archive | ConvertFrom-Json
$changed.status
$changed.proof.receipt.backend.status
$changed.export.refinement
$changed.samples[0].execution.status
$changed.replay.changed
```

程序返回非零退出码。预期依次看到 `export_mismatch`、`proved`、`open` 和 `execution_checked`。可以继续查阅独立核验的程序定理和当前 Python 运行。只要文件有改动，即使只是增加注释，也须重新建立该文件与定理的关系。

重放会从当前输入重建每层证据，旧报告只参与比较。`replay.changed` 列出变化的部分。更换后端环境、导出源码、解释器、数据或预算时，调用方可以分别检查受影响的层次。报告比较失败也会返回非零退出码。

## 3. 对应定理如何成立

[通用 Lean 驱动器](../../../formal/ORProof/Refinement.lean)要求提供可判定的循环守卫与动作谓词、有限枚举域及其覆盖证明。`selectSpec` 证明只要存在合法动作，枚举就能给出合法且评分最小的动作。`transfer` 对剩余循环头访问次数归纳，将全动作的 `Within` 结论转给可执行函数 `drive`。对于每个适用初态，都存在返回值和完整动作列表，满足以下条件。

1. 执行函数返回这对动作和结果，沿途每个状态安全，每一步动作合法且评分最小。
2. 退出时守卫为假，交付值来自同一轨迹的末状态，满足原后置条件。
3. 动作列表长度加一次退出检查不超过初始访问预算。无选择循环用单一内部动作推进，外部观察会去掉这些内部动作。

[标量导出](../../../formal/scalar_export.py)从实际程序读取动作范围和评分。[双机导出](../../../library/move_export.py)先运行扫描，再把找到的作业编号交给放置循环。空输入提前交付，两个循环的访问次数均为零。对非空输入分别核验两个访问次数的上界。访问次数不能替代解释器工作预算、位复杂度或墙钟时间。

### 3.1 失败与旧记录

- `comparison_incomplete` 表示存在未完成的具体对照。输入不满足声明时记录 `inapplicable`。解释器受 `--fuel` 和 `--limit` 约束。单个差分样例超过 4096 个轨迹事件或 16384 个输入编码位时保留 Python 记录，跳过 Lean 求值。
- `observation_mismatch` 按动作、访问次数和决策分别报告差异。两份指派具有相同目标值仍可能违反指定选择器的行为。差分失败不能直接否定全部合法动作的数学保证。
- `orproof.program-execution.v3` 记录解释器身份和默认策略。版本改变时拒绝沿用旧的实现绑定。v1 和 v2 记录仍按其原有字段重放，不补签实现版本。解释器摘要在当前进程首次使用时采集，更换实现后应使用新进程。
- [回归测试](../../../tests/test_refinement.py)覆盖替换文件、同费异策、输入映射错误、预算不足、后端失败及伪造回执。

```powershell
python -B -m unittest tests.test_refinement
```
