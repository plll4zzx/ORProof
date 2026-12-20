# ORProof 双机调度的任意规模上界

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P3-02 从实际双机程序生成 Lean 机器、证明全动作上界和重放证据。覆盖[开发计划第 3.1 节](../../implementation-plan.md)的双机程序验收。

## 1. 定理的输入与输出

[原问题](../../../examples/two_machines.json)有任意多个编号不同的作业，工时为非负整数。两台机器相同，决策 $m_j\in\{0,1\}$ 指定作业 $j$ 的去向。$C(m)$ 是两台机器中较大的总工时。[契约](../../../examples/analysis/b01.json)固定参考下界

$$
B=\max\left(\max_{0\le j<n}p_j,\left\lceil\frac{\sum_{j<n}p_j}{2}\right\rceil\right).
$$

空集上的最大值和总和均取零。对每个 $n$ 和每个长度为 $n$ 的工时向量，Lean 核验以下结论。

1. 对原问题的每个可行指派 $y$，有 $B\le C(y)$。
2. 在[离线观察模型](../../../examples/analysis/offline.json)下，[首件移位程序](../../../examples/program/move_first.orp)生成的两段循环均会终止。每个选择点至少有一个合法动作，每种合法选择都产生可行结果 $m$，满足 $3C(m)\le4B$。
3. $B=0$ 时直接得到 $C(m)=0$。全程采用整数不等式，无需除以 $B$。空输入走提前返回分支。

例如 $[2,2,2]$ 的 $B=3$，三件作业都恰好等于阈值，程序保留原顺序。分配第二件后两台机器负载相同，第三件可以交给任一台。全部四条执行都得到 $C=4$。[独立下界检查](../p5/analysis-check.md)覆盖全部八个可行指派。[性能分析入口](performance.md)将程序与独立下界放入同一个 Lean 环境，检查算法类紧性。

## 2. 生成和重放

在项目根目录使用[指定的 Lean 版本](../../../formal/lean-toolchain)执行以下命令。无需实例文件。

```powershell
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m library.move_first
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m library.move_first --replay-proof $file | ConvertFrom-Json
    $r.status
    $r.graph.scope
    $r.graph.nodes | Select-Object name, path, dependencies
    $r.target_source
    $r.trust
} finally {
    Remove-Item -LiteralPath $file
}
```

预期状态为 `kernel_loop_checked`。用 `--problem`、`--contract`、`--analysis` 和 `--program` 指定其他文件。重放根据当前输入重新生成程序、目标和依赖摘要，比较完整目标图后重新调用 Lean。旧报告的成功标签、源码和公理结果不会被执行或采信。报告的 `target_source` 包含完整定义、量词、定理与公理审计命令。

### 2.1 证明如何对应到程序

[翻译器](../../../library/move_first.py)检查两个过程的块、分支、回边、写入目标与返回值，从带类型表达式生成首件扫描、作业映射、过程调用、选择守卫和同时更新。生成的 Lean 定义须与[调度证明库](../../../formal/ORProof/Allocation.lean)所需的机器相符。两段循环都使用[通用循环规则](../../../formal/ORProof/Loop.lean)。向量用自然数上的函数表示，只有长度内的分量参加求和和可行性判断。下标和有符号减法必须满足相应的范围条件。

Table 2-1-1. 从程序事实到上界的主要步骤。

| 目标 | 证据 | 对照修改 |
| --- | --- | --- |
| `referenceOK`、`postOK` | 原目标等于两台负载的最大值，参考量不大于任何可行费用，比例来自宿主 | 更换目标、下界或比例 |
| `scanOK`、`firstOK` | 只提前首个满足 $3p_j>2B$ 的作业，若无此类作业则全部满足小作业界 | 修改阈值或首次放置 |
| `orderOK`、`permutationOK` | [正反索引](../../../formal/ORProof/Indexed.lean)互逆且保持范围，重复工时仍按编号分开 | 取消移位区间的减一 |
| `callOK`、`choicesOK` | 过程满足前后条件，允许动作恰为当前最轻机器 | 放宽守卫以允许较重机器 |
| `ledgerOK`、`workOK` | 每台负载等于已处理且分给该机器的工时，加入当前作业后的总量至多为 $2B$ | 给记账公式多加一个单位 |
| `monotoneOK`、`capacityOK`、`preserveOK` | 负载单调，首次放置后保有大作业证据或所有作业都小，每一步保持容量界 | 删除任一前提节点 |
| `packOK`、`checkedLoop` | 合并扫描、放置和空输入出口，两段循环各至多访问循环头 $n+1$ 次 | 调换作用域或遗漏出口 |

### 2.2 局部容量为什么足够

设当前负载为 $a,b$，待放工时为 $q$，选中机器的放置后负载为 $z$。由合法动作可知 $z\le a+q$ 且 $z\le b+q$。排列和记账给出 $a+b+q\le2B$。

- 首件放置前两台负载均为零，故 $z\le q\le B$。
- 若 $3q\le2B$，相加得到 $2z\le2B+q$，因此 $3z\le4B$。
- 否则首件已经使某台负载超过 $2B/3$。若该负载是 $a$，则 $z\le b+q\le2B-a$。另一台的情形对称。

未选机器负载保持不变。循环结束时每个作业恰好记入一台机器，故两台机器的上界共同推出原目标上界。

## 3. 适用边界与失败检查

[回归测试](../../../tests/test_move_first.py)同时检查 Lean 结论和解释器的边界实例。运行方式如下。

```powershell
python -B -m unittest tests.test_move_first
```

当前规则只支持上述两段循环、纯二元辅助过程、离线全动作契约和指定的向量布局。超出片段会返回 `E_ENCODING`，后端超时返回 `unknown`。证明失败时应查看 `diagnostic_goals`，判断算法违约还需要独立反例。

Python 翻译仍在信任边界内。解释器与 Lean 机器的实现对应、算法类成员资格、位复杂度以及在线执行均未由本定理证明。阈值取自传入程序，当前没有自动搜索该阈值。
