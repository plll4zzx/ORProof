# ORProof 双机调度实例下界

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：B01 的必要条件、反例和独立重放。

## 1. 如何使用这份证据

单个实例可以排除过强的统一保证。这个入口只核验下界。要断言给定算法达到该界，还要在相同任务上核验[程序族上界](../p3/move-first.md)和[紧性](../p3/performance.md)。分析声明的早期评审见[P1-10 记录](../p1/p1-review.md)。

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

在项目根目录使用 [Lean 工具链](../../../formal/README.md)运行下列命令。第二次调用只从报告提取证书，重新生成核验目标。外层状态和旧的核验回执不会作为证明输入。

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

预期结果为 `kernel_lower_checked`，`result.lower.rat` 为 `[4,3]`。`program_upper` 和 `tightness` 均为 `open`。将同一证书用于[最优值基准](../../../examples/analysis/optimum.json)或[在线模型](../../../examples/analysis/online.json)时会被拒绝。可以在新作用域重新求界。

`exact_finite` 仅表示宿主有限枚举。`lean` 额外检查生成的有限数学命题，仍信任从声明到 Lean 的编码。默认枚举上限为 100000 个指派，超限返回 `unknown`。Lean 编码限制为 64 个标量决策槽和 4096 个展开项，要求静态下标、范围和除数。无法编码时保留诊断。该路径没有证明执行器与程序语义一致。

## 3. 分阶段验收

1. P2 用结构化与文本入口生成相同的程序，记录选择器、提前出口和原顺序反例轨迹。[在线决策检查](../p2/online.md)用相同可见前缀、不同未来作业检测越权重排。
2. P3-05 的[性能分析入口](../p3/performance.md)检查首件、小作业和后续大作业的两种机器位置，另行覆盖空输入和 $B=0$，并对给定程序与下界实例核验紧性。
3. P4-07 从原行重放精确线性组合，再向原程序回传。B01 的小作业界为 $2z-t\le2$。B14 的 repair2 由 $4e_1+2(e_1+e_2)\ge8$ 加上常数 6 得到费用下界 14。两项推导可共用组合规则，原行必须各自取得。
4. P5-07 在固定离线任务中搜索阈值和程序，验证 $t=2/3$ 对应的族上界，再与独立下界合成紧性。维持基准、输入域和计算模型一致，并按来源分别记录人工推导、搜索结果与 Lean 证明。
