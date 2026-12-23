# ORProof v0.2.0-alpha 通用组件与自动核验

> 写作日期：2026-12-23
>
> 范围：在确定性整数程序中更换算法、复核最优性或近似比，并复现实验。从完整源码根目录运行。

[English walkthrough](quickstart.md) · [项目首页](../../README.md) · [中文文档](../README.md)

**第一次运行。** 下载并解压完整源码，在能看到 `frontends` 和 `examples` 的目录使用 Python 3.11 运行以下命令。仅需标准库，无需安装 Lean 或求解器。Windows 也可将 `python` 替换为 `py -3.11`。

```sh
python -m frontends.experiment
python -m frontends.experiment --case 13 5
python -m frontends.experiment --case 1 1
```

先看最后一行程序 `serial`。第一组输入中它得到了最优的 23 分，第二组输入中它消耗了库存却没有记录完成的组合订单。此时 `E_INVARIANT` 表示循环不变量不成立。命令成功退出表示按预期复现了错误对照。转到[完整实验](#4-复现实验)查看各版本差异，或继续替换算法。

## 1. 只换算法

[订单任务](../../examples/p7/assembly/match-task.json)给定主件数 $a$ 与配件数 $b$。组合订单 $x$ 和单件订单 $y$ 各为 0 到 8 的整数，满足 $x+y\le a$ 和 $x\le b$。目标是最大化 $3x+y$。样例输入为 $(13,5)$。

使用 Python 3.11 标准库。下面的命令适用于 macOS 和 Linux 的 shell。把新程序放在源码根目录下的 `.tools/`，保留原任务和它引用的文件。

```sh
mkdir -p .tools
task=examples/p7/assembly/match-task.json
cp examples/p7/assembly/doubling.orp .tools/trial.orp
python -B -m frontends.compose "$task" --program .tools/trial.orp
```

程序从每批 1 件开始，批量逐次翻倍。一次 `update` 中的四个右式都读取进入指令时的状态。样例返回 $x=5,y=8$，总分 23。终端显示计划摘要、证明入口、义务摘要及相关行号。此时 `typed_family` 为 `not_run`。

可以将初始批量改为 2，再运行上面的最后一条命令。用 `--json` 对照两次的 `plan.goal.statement` 和 `plan.goal.obligation`。前者描述同一目标，后者绑定本次程序。入口先检查原任务，再在内存中替换程序或实例并重新编译。原文件缺失或摘要不符会被拒绝。

## 2. 让 Lean 复核

从可信来源独立核对[清单 170](../legacy/README.md#170-跨问题结构迁移与引理复用)和[组件目录](../../library/p7/ScalarKit.json)。配置 [Lean 4.19.0](../../formal/lean-toolchain) 与配套 Lake。证明阶段会编译并执行本地 Lean 源码。保留上节的变量，选用未使用过的报告路径。

```sh
export ORPROOF_BASELINE=b0fec8e39a7537e424b3e98194c54e5fc23c8a88a271e1e036d8345cb4865de9
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m frontends.compose "$task" --program .tools/trial.orp --prove "$ORPROOF_BASELINE" --report .tools/trial.json
```

要限定此前审查过的计划，可加 `--plan` 和首次试跑的 `Plan` 值。将核验输出的 `Digest` 单独保存。重放时使用原任务、程序、实例、报告和独立保存的摘要，不能从待检报告重新计算期望值。

```sh
read -r digest
python -B -m frontends.compose "$task" --program .tools/trial.orp --prove "$ORPROOF_BASELINE" --report .tools/trial.json --expect "$digest"
```

执行第一行后粘贴摘要并回车，再执行第二行。成功时输出 `Replayed`。换用另一份原任务，即使替换后的程序相同，也不能沿用该报告。

Table 2-1. 根据定型程序结构与原契约选择的证明入口。

| 程序结构 | 最优性 | 近似比 |
| --- | --- | --- |
| 无循环 | [StackOptimal](../../library/p7/StackOptimal.lean) | [StackRatio](../../library/p7/StackRatio.lean) |
| 一个或连续多个顶层标量循环 | [ScalarWhile](../../library/p7/ScalarWhile.lean) | [ScalarRatio](../../library/p7/ScalarRatio.lean) |

入口从任务取得问题、方向、单位、分析和契约。算法作者无需为下列程序另写 Python 核验器、Lean 定理或证明配置。可以把上面的任务换成[人员配置](../../examples/p7/staffing/task.json)。需求为 $a+b$，安排 $s$ 人，每人费用 2，每个缺口损失 5，最多安排 12 人。原目标改为最小化 $2s+5\max(0,a+b-s)$，核验器仍从同一组件目录选取入口。

```sh
python -B -m frontends.compose examples/p7/staffing/task.json --prove "$ORPROOF_BASELINE"
python -B -m frontends.compose examples/p7/assembly/limited-task.json --prove "$ORPROOF_BASELINE"
python -B -m frontends.compose examples/p7/secondary/task.json --prove "$ORPROOF_BASELINE"
```

### 2.1 连续循环与跨任务复用

[三段人员配置](../../examples/p7/sequence/batch.orp)在第二段根据剩余人数决定一次增加一人或两人。[两段材料切割](../../examples/p7/sequence/cut.orp)使用不同的约束和目标方向。每段都要写明不变量和下降量。入口按程序结构加入[后继规则](../../library/p7/StackSequence.lean)，在退出后检查下一段的初始条件。以下命令沿用本节已核对的清单。

```sh
first=examples/p7/sequence/batch-task.json
second=examples/p7/sequence/cut-task.json
python -B -m frontends.compose "$first" --also "$second"
python -B -m frontends.compose "$first" --also "$second" --prove "$ORPROOF_BASELINE" --report .tools/series.json
```

一次可核验一至八个不同任务，重复使用 `--also` 追加任务。`--program` 和 `--instance` 只替换首项。用 `--plan` 固定整批的 `Batch plan`。重放在第二条 Python 命令后追加 `--expect` 和另存的整批摘要。顺序、原任务、替换文件或证明组件改变时，旧报告不能重放。

加 `--json` 可逐项比较 `items[].counts` 的样本执行费用和 `items[].verification` 的核验工作。相邻任务只有公共库、审计声明及环境完全匹配时才复用。每项重新核验局部义务和当前程序的定理。报告中的 `proof.changes` 列出声明差异与定理依赖，`proof.reports` 保存各任务的独立运行与证明。缓存仅在本批有效，销毁后由新进程逐项从单文件重建。核验源码字节数不衡量用时。

## 3. 哪些错误能被发现

```sh
python -B -m frontends.compose "$task" --program examples/p7/assembly/limited.orp
python -B -m frontends.compose "$task" --program examples/p7/assembly/serial.orp --prove "$ORPROOF_BASELINE"
printf '%s\n' '{"a":1,"b":1}' > .tools/one.json
python -B -m frontends.compose "$task" --program examples/p7/assembly/serial.orp --instance .tools/one.json
```

三次命令都应返回 2。第一条把单件上限降到 4，样例只得 19 分，低于 23 分。[独立的二倍契约](../../examples/p7/assembly/ratio.json)要求最优值不超过返回值的两倍，满足该契约并不意味着最优。第二条在样例上最优，但未能证明程序族最优性。第三条给出了具体原因。先扣减主件再读取库存，使配件和已完成订单的计数不再匹配，第 7 行报告 `E_INVARIANT`。

## 4. 复现实验

```sh
mkdir -p .tools
python -m frontends.experiment --csv .tools/cases.csv
python -m frontends.experiment --case 13 5 --json
```

对 $0\le a,b\le17$ 的 324 组输入逐例运行五份程序。用独立枚举的 81 对候选决策过滤不可行点，取最高分对照。每行保存输入、输出、最优值、步数和诊断。CSV 路径须未使用。

Table 4-1. 订单分配实验，共 1620 次执行。

| 程序 | 原契约 | 通过实例检查 | 达到最优 | 不变量失败 | 总步数 |
| --- | --- | ---: | ---: | ---: | ---: |
| match | 最优 | 324 | 324 | 0 | 2750 |
| doubling | 最优 | 324 | 324 | 0 | 3634 |
| direct | 最优 | 324 | 324 | 0 | 324 |
| limited | 二倍 | 324 | 198 | 0 | 2750 |
| serial | 最优 | 143 | 143 | 181 | 2888 |

![拆开更新导致 181 次不变量失败，限制单件数量导致 126 次未达最优](images/assembly-grid.svg)

Fig. 4-1. 横轴为主件数，纵轴为配件数。黑框标出样例。左图红色表示不变量失败，右图橙色表示满足二倍保证但未达最优，浅绿色表示最优。用 `python -m tests.p7.assembly_figure` 可从本次执行重新生成 SVG。

步数包含失败前已执行的指令，不衡量表达式成本或耗时。实验显示单一样例会漏掉错误，也能区分近似与最优。它没有比较求解器性能。程序族结论来自单独的 Lean 核验。

## 5. 如何解释结果

- 正常调用返回 0 表示样例通过，并且本次请求的程序族核验已通过。省略 `--prove` 时只检查样例。来源、摘要或运行环境错误返回 1。实例错误、反例或请求的证明未闭合返回 2。命令行参数错误由参数解析器单独提示。
- `instance_proof` 只覆盖指定实例。`typed_family=proved` 覆盖该定型栈程序和原契约下的全部合法输入。共享组件检查与独立进程从头核验须一致。`open` 本身不能判定算法错误。
- 自动入口要求确定性、无变换和无可编辑节点。无循环策略有搜索深度限制。各段循环需要作者给出不变量与下降量，取值和算术须在现有引理能力内。嵌套循环、任意非线性推理和通用不变量合成仍未覆盖。
- 原文解析、定型及宿主解释器的全输入对应仍待核验。交叉模型实验由开发者设计，不能替代独立未见题验收。
