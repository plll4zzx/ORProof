# ORProof 通用循环规则与族最优性证明

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P3-01 的首个可执行片段。覆盖标量整数问题、全动作循环、目标图重建和 Lean 内核核验。对应[详细设计第 4 节与第 5 节](../../detailed-design.md)。

## 1. 证明了哪个结论

[容量问题](../../../examples/step_capacity.json)包含任意非负整数参数 $C$。选择整数 $x$，满足 $0\le x\le7$ 和 $2x\le C$，目标是最大化 $x$。[递增程序](../../../examples/program/increments.orp)从零开始。当还能增加一个单位时，允许选择 1 或 2，只要新值仍可行。

[宿主契约](../../../examples/contracts/family_optimal.json)要求对所有合法输入和每条允许执行返回最优解。对生成的 Lean 机器，初始度量为 7，至多访问循环头 8 次。终止时返回的 $x$ 可行，且对任意原可行决策 $y$ 都有 $y\le x$。该结论包含容量为零、奇数容量和任意大的容量。优先选取小步或大步均可，证明覆盖全部合法选择。

### 1.1 运行和重放

以下命令在项目根目录运行。使用项目固定的 [Lean 工具链](../../../formal/lean-toolchain)。不需要提供实例数据。

```powershell
$proof = @("examples/step_capacity.json", "examples/contracts/family_optimal.json", "examples/analysis/increments.json", "examples/program/increments.orp", "--dialect", "orproof.program.text.v1")
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m frontends.program @proof --prove-loop
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m frontends.program @proof --replay-proof $file | ConvertFrom-Json
    $r.status
    $r.graph.nodes | Select-Object name, path, dependencies
    $r.trust
} finally {
    Remove-Item -LiteralPath $file
}
```

预期两次检查均为 `kernel_loop_checked`。报告中的 `target_source` 显示实际核验的 Lean 程序与定理。重放仅提取目标图，重新降低当前程序、重建命题、比较完整作用域并再次调用 Lean。旧报告中的状态、源码和公理列表不作为证明输入。

## 2. 通用规则如何连接具体程序

[通用 Lean 规则](../../../formal/ORProof/Loop.lean)将一次循环头访问定义为一次安全检查，随后进入循环体或交付结果。若守卫成立，必须存在合法动作，且每个合法动作的后继都满足剩余预算内的正确性。若守卫不成立，返回值必须满足原后置条件。`sound` 通过对剩余循环头访问次数归纳，将局部义务合并为总正确性结论。

[翻译器](../../../formal/loops.py)从与解释器相同的带类型控制流图读取顺序初始化、守卫、不变量、度量、选择条件、并行更新和出口。它按原问题的域、约束和目标方向构造可行谓词和最优性命题。所有右值使用同一个更新前状态。无选择语句时使用一个固定动作。

### 2.1 目标图与失败定位

Table 2-1-1. 每个目标的含义与对应破坏性检查。

| 声明 | 证明义务 | 失败示例 |
| --- | --- | --- |
| `initOK` | 输入假设推出初态不变量 | 初值超出可行域 |
| `safeOK` | 每个不变量状态满足头部安全要求，原始度量非负 | 度量在合法状态下为负 |
| `enabledOK` | 守卫为真时至少有一个合法动作 | 最小步长改成 3，使候选域内无合法值 |
| `preserveOK` | 每个合法后继保持不变量 | 更新表达式多加 1 |
| `decreaseOK` | 每个合法动作严格减小度量 | 允许步长为零 |
| `exitOK` | 退出时原决策可行且优于或等于每个可行比较解 | 总是返回零 |
| `checkedLoop` | 由通用规则合成根结论 | 缺少任一前提、引用成环或作用域不一致 |

图中绑定程序、问题、契约、分析任务、动作量词、规则版本、翻译器与 Lean 依赖摘要。核验器拒绝额外的成功标签、遗漏节点、循环依赖及错误命题。后端超时保留 `unknown`。局部证明失败只说明目前的证明没有闭合，判断程序违约需要独立反例。

```powershell
python -B -m unittest tests.test_loop_kernel
```

## 3. 信任与适用范围

- 当前自动翻译接受离线、无资源上限、问题族、全动作、单个最优性保证的解契约。至少一个整数输入参数，单个有界整数决策。表达式限于整数线性算术、比较及合取和析取。
- 主程序由整数初始化、一个循环和直接返回组成。循环体允许一个常数大小为 1 至 64 的选择点与一条同时更新，也可只写同时更新。评分表达式须在支持的全定义片段内。选择偏好不用于缩小合法动作集合。
- 向量、嵌套循环、过程调用、提前返回、在线权限、外部能力与区域搜索仍需各自的翻译规则。超出片段返回 `E_ENCODING`，禁止省去无法翻译的块。
- Lean 检查的是由宿主构造的数学机器。Python 到 Lean 的翻译仍受信任，实际解释器与数学机器的对应、算法类成员资格、位复杂度与完整预算仍开放。循环头访问次数与解释器基本块数分别计量。
- [双机调度族上界](move-first.md)复用本节的通用循环规则，通过单独的向量程序翻译器核验两段循环。[双机调度实例下界](../p5/analysis-check.md)可独立重放。
