# 生产排程与费用流重构

> 写作日期：2026-12-22
>
> 范围：在合成订单上核对交付规则、模型变换、修复授权和目标次序。另用双产品分配和费率选择检查程序族证明。

以下命令从仓库根目录运行。环境和工具链见[命令指南](../guides/commands.md)。

## 1. 识别总产能检查遗漏的条件

三笔订单各需两件，至少两件必须在第一班完成。`late` 场景第一班只能生产一件，第二班可生产五件。虽然总数为六，原任务仍不可行。检查哪一条约束在松弛表示中消失。

```powershell
python -B -m frontends.production examples/production/task.json --case late
python -B -m frontends.production examples/production/task.json --case repair2
```

**从违例追到原文。** 按[条款核对命令](../guides/commands.md#24-排程模型对照和知识检索)重放 `late`。松弛模型的 `missing_hard` 列出 BR03。原模型的 `/constraints/10` 指向订单 H 在第二班额外产能上的分配，返回点把 1 件安排在该位置。若更换场景，即使条款相同也要重新绑定快照。基本场景的松弛解恰好可行，仍须保留交期规则缺失的记录。

## 2. 在授权的修复任务中比较方案

`repair2` 允许两班都购买额外产能。先最小化费用，再在同费方案中最小化变动。应核对最低费用 14、变动 2、两班各补一件。不能用修复任务的可行解覆盖原任务的不可行结论。

```powershell
python -B -m frontends.knowledge --task examples/production/task.json --case repair2 --group H B C --verify
python -B -m frontends.cooperate --case repair2 --reference absolute --tolerance 0/1
```

**采购优先的独立修复任务。** [按报价核对](../guides/commands.md#24-排程模型对照和知识检索)时，先最小化额外产能的实际采购额，再最小化含采购在内的全部费用，最后最小化变动件数。采购单价是完整单价，计算总费用时只计一次。

Table 2-1-1. 合成报价及最低采购额。

| 报价 | 第一班采购件数 | 第二班采购件数 | 采购额（元） | 总费用（元） | 变动件数 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `repair1` | 0 | 1 | 3 | 8 | 1 |
| `repair2` | 1 | 1 | 10 | 14 | 2 |
| `reprice` | 2 | 0 | 14 | 18 | 2 |

`late` 只允许补第二班。包含订单 H 和第一班两个产能桶的割仍缺 1 件，因而没有采购解。以上结果只适用于各自报价。核验不会确认报价、修改原任务或发布方案。

比较整数分配与费用流时，检查锁定量、交期、解码后的决策及两个目标。费用相同仍可能对应不同排程。见[规则和枚举对照](../legacy/p5/production-case.md)、[重构证据](../legacy/p5/reformulation.md)与[协同求解](../legacy/p5/portfolio.md)。合成结果不能代替业务授权、线上回放或发布。

## 3. 两个情景是否能共用同一份排程

沿用 [B14 输入](../../examples/production/task.json)的需求、交期、锁定和零采购条件。A、B、C 的两班正常产能分别为 $(3,3)$、$(2,4)$、$(3,4)$。[投影器](../../library/allocation/fixed.py)令三笔订单的第一班数量分别为 $h,b,c$，每项介于 0 到 2。第二班取补数，两个采购列恒为零。令 $q=h+b+c$，则产能要求为 $6-u_2\le q\le u_1$。交期和锁定分别保留 $h\ge 2$ 和 $h\ge 1$ 两条规则。只请求可行性，BR06 的字典序最优性未纳入本次证明。

[运行命令](../guides/commands.md#240-固定决策与语义对应)分别核对原模型每个情景的 1000 种交货分配，以及简化模型的 27 个点。A 与 B 共同要求 $q\ge 3$ 且 $q\le 2$，因此没有公共解。B 与 C 共同允许 $(h,b,c)=(2,0,0)$，对应 H 在第一班、B 和 C 在第二班全部完成。

Lean 证明范围是简化后的固定任务。原模型到简化任务的对应使用 Python 穷举，不能据此批准采购或上线。快照变化须独立核验。[决策安全](../theory/decision-safety.md#32-在-b14-上区分事前承诺和事后重排)给出逐情景的独立复核方式。

## 4. 按事件重放一次产能变化

**产能变化后，旧解的费用证明仍留在历史中，当前采用资格需要重新判断。** 按[事件命令](../guides/commands.md#248-重放生产决策事件)运行。下面的时间相对 06 时 00 分，以秒计。完整事件见[输入文件](../../examples/production/events.json)。

Table 4-1-1. 合成事件的关键检查。

| 到达时间 | 事件编号 | 应观察到的结果 |
| --- | --- | --- |
| 1805 | `early` | 采购方案尚不可见 |
| 1820、1821 | `A` | 正常采用一次，同编号重试不重复采用 |
| 1831 | `keep` | 新请求超时，已批准的当前计划仍可续用 |
| 1840 至 1850 | `reserve`、`made`、`updated` | 锁定 C 的一件，H 的重复完成确认只计一件，保留原最优下界 |
| 2101、2103 | `old`、`stop` | 第一班产能下降，旧解违反 BR02，停止采用并转人工 |
| 2110 | `earlier` | 迟到信息修订区间 $[1950,2050)$，复核 `inFlight`。当前场景仍是 `loss2` |
| 2111、2112 | `original`、`secondOnly` | 直接求解和仅加购第二班均不可行 |
| 2113 | `weaker` | 只比较费用会漏掉变动目标，宿主拒绝 |
| 2120 至 2124 | `new`、`pending`、`C` | 修复费用 14，变动 2。采购批准前停发，两项批准后模拟采用 |
| 2140、2141 | `tooLate`、`keepRepair` | 新候选已超时，仅能续用原来批准的同一任务方案 |
| 2152、2400 | `manual`、`expired` | 撤销采购批准后不能回退，快照过期后不得采用 |

审批记录直接引用对应 `plan` 结果的 `digest`。修改输入后，先运行到该候选再核对审批。旧批准不能自动沿用。`proof.scope` 限于合成采用条件。真实身份验证、实际执行时限与业务系统回执仍需另行验收。

## 5. 固定核验器后接入两种产品的分配程序

**两种产品共用一项产能。** [原问题](../../examples/p7/priority/problem.json)给出需求 $a,b$ 和总产能 $c$，三者均为任意自然数。两条产线各最多交付 7 件，每件消耗一个单位的产能。以整数 $x,y$ 表示交付量，最大化 $2x+y$。[程序](../../examples/p7/priority/priority.orp)先满足单位收益较高的需求，再使用剩余产能。

$$
x=\min(a,7,c),\qquad y=\min(b,7,c-x).
$$

**为什么最优。** 取任意可行交付量 $u,v$。第一条线有 $u\le x$。若第二条线用尽剩余产能，则 $x+y=c\ge u+v$。否则第二条线已达到需求或产线上限，故 $v\le y$，仍有 $x+y\ge u+v$。将两个不等式相加得 $2u+v\le 2x+y$。[引理](../../library/p7/PriorityProof.lean)只要求两项上限及总量非负，证明时再代入本题上限。

**如何接入。** 最初接入时保持[清单 151](../legacy/README.md#151-逐版重建程序族证明图)的 1080 个受保护文件不变。当前版本使用[清单 152](../legacy/README.md#152-从原始契约重建全输入命题)自动生成最优性命题。增加[统一任务](../../examples/p7/priority/task.json)、[全输入目标](../../library/p7/PriorityGoal.lean)、证明和[证明包](../../library/p7/PriorityFamily.json)，使用[同一入口](../guides/commands.md#26511-逐版重建程序族证明图)。先根据独立记录设置 `ORPROOF_BASELINE`，按前述指南核对获准执行的 Lean 文件。

```sh
dir=$(mktemp -d .tools/priority.XXXXXX)
task=examples/p7/priority/task.json
pin=4c55dfe78c7ddf7673c558038ee314ca0e3cca3e256ea693970ae794d4efe2a2
python -B -m frontends.family_evidence run "$task" --baseline "${ORPROOF_BASELINE:?}" --profile PriorityFamily.json --profile-pin "$pin" --report "$dir/report.json"
```

另行保管首次输出的摘要，重放前设置 `ORPROOF_EXPECT`。

```sh
python -B -m frontends.family_evidence replay "$task" --baseline "${ORPROOF_BASELINE:?}" --profile PriorityFamily.json --profile-pin "$pin" --report "$dir/report.json" --expect "${ORPROOF_EXPECT:?}"
python -B -m unittest -v tests.test_p7_priority
```

**怎样区分实例与全输入。** 需求为 4 和 8、产能为 9 时，实例入口核对 64 个决策点，交付 4 和 5，收益为 13。全输入定理证明定型栈对所有合法输入都有唯一报告，决策最优且恰有一条返回事件。终止结论限于该语义，事件数没有计入表达式的位运算成本。

[测试](../../tests/test_p7_priority.py)在两项需求各取 0 至 9、产能取 0 至 16 的 1700 组输入上逐点枚举。若仅把程序中第二条线的上限从 7 改成 5，原样例仍最优，旧全输入证明却失效。需求为 0 和 6、产能为 6 时，修改版只交付 5 件，原版可交付 6 件。这是公开的开发对照。[最优性证明](../../library/p7/PrioritySource.lean)直接引用从原问题和定型项分别生成的命题。源文到程序控制流、量纲、解释器全域对应和业务含义仍需复核。

## 6. 按任意期数选择生产费率

**决策。** 在排产前统一选择整段合同的费率方案。原方案的费用差为零，替代方案第 $i$ 期相对原方案的费用差为整数 $r_i$。正值表示加价，负值表示节省。选替代方案时 $x=1$，沿用原方案时 $x=0$。[目标](../../examples/p7/tariff/problem.json)为最小化 $x\sum_{i=0}^{n-1}r_i$。

**算法与证明。** [程序](../../examples/p7/tariff/scan.orp)从零开始累计，只在总差为负时切换。[Lean 证明](../../library/p7/Tariff.lean)在第 $i$ 次到达循环头时把两个变量分别对应到 $i$ 和前 $i$ 项的和。读下一项前必须证明 $i<n$。在 $i=n$ 时，与两个可行选择逐一比较即可。空合同和总额相等时程序都沿用原方案。验证不要求对期数设统一上限。

**为什么需要反例。** 用同一个[证明包](../../library/p7/TariffFamily.json)核对三份程序。样例为 $[3,-5,0]$，最后一期恰好为零，三者都会选择替代方案。将输入改为 $[-2]$ 即可发现漏读。

Table 6-1-1. 循环条件与证明结果。

| 程序 | 继续条件 | 样例执行步数 | 单期费用差为 $-2$ 时的决策 | 全输入结论 |
| --- | --- | --- | --- | --- |
| [逐期扫描](../../examples/p7/tariff/scan.orp) | `i < n` | 14 | 1 | 最优 |
| [等价改写](../../examples/p7/tariff/next.orp) | `i + 1 <= n` | 14 | 1 | 最优 |
| [漏读末期](../../examples/p7/tariff/short.orp) | `i + 1 < n` | 11 | 0 | 证明未通过，已找到反例 |

**复核。** 按[命令指南](../guides/commands.md#26511-逐版重建程序族证明图)核对源码、证明包和基线。将 `name` 依次设为 `scan`、`next`、`short`，每份报告使用独立路径。重放时使用同一版本首次运行后另存的摘要。

```sh
name=scan
dir=$(mktemp -d .tools/tariff.XXXXXX)
task=examples/p7/tariff/$name-task.json
pin=9ca9aaa08c0c467270457ba8ecaa3fcf31b46b74d94ec80604c4b2b91877c661
python -B -m frontends.family_evidence run "$task" --baseline "${ORPROOF_BASELINE:?}" --profile TariffFamily.json --profile-pin "$pin" --report "$dir/$name.json"
```

```sh
python -B -m frontends.family_evidence replay "$task" --baseline "${ORPROOF_BASELINE:?}" --profile TariffFamily.json --profile-pin "$pin" --report "$dir/$name.json" --expect "${ORPROOF_EXPECT:?}"
python -B -m unittest -v tests.test_p7_stack_induction tests.test_p7_stack_all
```

核对[归纳规则](../language/proofs.md#2210-循环次数由输入决定时怎样证明)时，还应测试错误断言、过小的下降量和错误累加。三者都能完成原样例。测试分别用更长的输入触发断言与度量错误，并用 $[0,1]$ 暴露每期多扣一单位的错误。以上实例为公开开发材料，未计入未见题验收。
