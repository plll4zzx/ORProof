# ORProof 设计核对与 P1-10 验收

> 写作日期：2026-12-20
>
> 范围：本次工作树中的设计增量、R38 至 R45、双机调度 B01 和生产排程 B14。核对项目内部定义、实现与可执行示例，未复核外部论文的实验结论。

## 1. 设计与实现是否一致

[需求](requirements.md)新增的八项要求均能在[详细设计](detailed-design.md)和[开发计划](implementation-plan.md)中找到对应内容。当前可以固定研究任务、比较基准和计算条件，重放有限实例上的必要条件。**程序对整个问题族的上界、算法类成员资格和紧性仍待证明。**

### 1.1 需要同步的地方

1. [开发计划第 2.1 节](implementation-plan.md)仍把多种建模形式、知识库和业务清单列为待推进。P1-08、P1-09、I1-01 已有首批实现，分别见[排程检查](../tests/test_production.py)、[知识检索](../tests/test_knowledge.py)和[费用流对照](../tests/test_flow.py)。I1 的业务授权和真实数据验收另行记录。
2. [详细设计第 2.1 节](detailed-design.md)的 `Decl` 尚未列出第 2.2、6.6 节定义的计算模型、算法类和分析任务。文本前端需要明确哪些对象可直接声明，哪些由编译器派生。P1-10 先通过独立的 `orproof.analysis.v1` 关联旧契约，保持 `orproof.contract.v1` 的字段检查。
3. [契约指南第 5 节](contracts-and-structures.md)描述的分析声明和负例已有实现。`AnalysisTask` 先固定问题、契约、计算模型、算法类、目标和信任策略。`bind_subject` 再绑定程序与选择器标识，生成独立义务。现阶段标识由调用者传入，后续须从可执行程序重建其语义身份。

### 1.2 逐项核对

Table 1-2-1. 新增要求与可复核的实现边界。

| 需求 | 当前证据 | 待验收 |
| --- | --- | --- |
| R38 性能分析 | [任务声明](../core/analysis/spec.py)与[原方向违反量](../core/contracts/check.py) | 从带类型程序生成执行域，覆盖提前出口 |
| R39 抽象与细化 | `algorithm-analysis.md` 给出覆盖和支配条件 | 检查分支遗漏、抽象点还原和新增约束来源 |
| R40 上下界与紧性 | [Lean 实例核验](../formal/analysis.py)覆盖所有可行指派 | 同一任务上的成员资格、程序族上界及取得性 |
| R41 证书回传 | [实例证书](../core/analysis/evidence.py)可脱离候选生成器重放 | 从可信原行重算乘子、检查归一化和回传 |
| R42 信息与成本 | [权限及计费测试](../tests/test_analysis.py)检查直接读取和预算 | 追踪缓存、预处理、外部调用和同前缀历史 |
| R43 研究方法 | [容量方法](../library/capacity.py)跨场景实例化，另有[核验器](../formal/capacity.py) | 按 `research-methods.md` 扩展方法目录与迁移验收 |
| R44 成果归因 | 任务、基准与程序可独立识别 | 冻结对照、候选谱系、消融、失败分母和留出评价 |
| R45 交付一致性 | [排程负例](../tests/test_production.py)覆盖同费异策、参数错位及快照变化 | I1-05 的可见时间、全流程时限、回退与授权 |

`related-work.md` 中的公开成果可作为复现对照。按已知推导构造的 B01 测试应计入开发集，不能再用作未见问题或独立发现的证据。

## 2. 双机调度能证明到哪一步

### 2.1 比较基准与量词

Table 2-1-1. 三种比较基准和一个原顺序反例。

| 输入 | 半总工时 | B01 下界 | 最优值 | 核对目的 |
| --- | ---: | ---: | ---: | --- |
| `[2,2,2]` | 3 | 3 | 4 | 两个下界同值，换成最优值后系数下界降到 1 |
| `[3,1]` | 2 | 3 | 3 | 漏掉最长工时会改变保证 |
| `[1,1,1]` | $3/2$ | 2 | 2 | 检查向上取整 |
| `[]` | 0 | 0 | 0 | 按原不等式检查，避免除以零 |
| `[1,1,2]` | 2 | 2 | 2 | 指派 `[0,1,0]` 的费用为 3，另有费用为 2 的指派 |

最后一行的违反量为 $3-(4/3)\cdot2=1/3$。该决策不能满足保证。要反驳某个程序还需证明它能沿合法轨迹作出这一决策。要排除整个算法类还需覆盖该类中的每个成员。

第一行则覆盖全部 8 个指派。Lean 核对给定实例的基准、最优见证、任意指派的费用界和系数必要条件。任何必须在该输入上交付可行解的算法，若承诺 $C\le\rho B$，就必须有 $\rho\ge4/3$。换成最优值基准只能从该输入得到 $\rho\ge1$。

### 2.2 重放方法与信任范围

在项目根目录使用 [Lean 工具链](../formal/README.md)运行下列命令。第二次调用只从报告提取证书，重新生成核验目标。外层状态和旧的核验回执不会作为证明输入。

```powershell
$inputs = @("examples/two_machines.json", "examples/analysis/b01.json", "examples/analysis/offline.json", "--data", "examples/analysis/three_equal.json")
$receipt = [System.IO.Path]::GetTempFileName()
try {
    $report = python -B -m frontends.analysis @inputs --class-lower
    [System.IO.File]::WriteAllLines($receipt, [string[]]$report, [System.Text.UTF8Encoding]::new($false))
    python -B -m frontends.analysis @inputs --replay $receipt
} finally {
    Remove-Item -LiteralPath $receipt
}
```

预期结果为 `kernel_lower_checked`，`result.lower.rat` 为 `[4,3]`。`program_upper` 和 `tightness` 均为 `open`。将同一证书用于[最优值基准](../examples/analysis/optimum.json)或[在线模型](../examples/analysis/online.json)时会被拒绝。可以在新作用域重新求界。

`exact_finite` 仅表示宿主有限枚举。`lean` 额外检查生成的有限数学命题，仍信任从声明到 Lean 的编码。默认枚举上限为 100000 个指派，超限返回 `unknown`。Lean 编码限制为 64 个标量决策槽和 4096 个展开项，要求静态下标、范围和除数。无法编码时保留诊断。该路径没有证明执行器与程序语义一致。

## 3. 分阶段验收

1. P2 用结构化与文本入口生成相同的程序，记录选择器、提前出口和原顺序反例轨迹。[在线决策检查](online.md)用相同可见前缀、不同未来作业检测越权重排。
2. P3-05 的[性能分析入口](performance.md)检查首件、小作业和后续大作业的两种机器位置，另行覆盖空输入和 $B=0$，并对给定程序与下界实例核验紧性。
3. P4-07 从原行重放精确线性组合，再向原程序回传。B01 的小作业界为 $2z-t\le2$。B14 的 repair2 由 $4e_1+2(e_1+e_2)\ge8$ 加上常数 6 得到费用下界 14。两项推导可共用组合规则，原行必须各自取得。
4. P5-07 在固定离线任务中搜索阈值和程序，验证 $t=2/3$ 对应的族上界，再与独立下界合成紧性。维持基准、输入域和计算模型一致，并按来源分别记录人工推导、搜索结果与 Lean 证明。
