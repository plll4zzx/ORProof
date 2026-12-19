# ORProof F0 循环核验实验

> 写作日期：2026-12-20
>
> 范围：前缀求和程序、Lean 证明、审计记录和负例重放。对应[开发计划](../docs/implementation-plan.md)的 F0-01 至 F0-03。

## 1. 从项目根目录重放

需要 Python 3.9 或更高版本与 [lean-toolchain](lean-toolchain) 指定的 Lean 4.19.0。Windows 下启动器优先使用项目内的 `.tools/lean-4.19.0-windows/bin`，其他环境使用 PATH 上的 Lake。核心实验只依赖 Lean 自带库。测试在临时目录中仅复制源文件与锁文件，重新编译后比对核验记录。

```powershell
python -B formal/f0.py
python -B formal/f0.py formal/examples/broken.json --contract formal/examples/sum.json
python -B formal/test_f0.py
```

第一条返回 `accepted` 和退出码 0。第二条有意返回 `open` 和退出码 1。第三条运行全部正反例。可对照[通过报告](reports/prefix.json)和[失败报告](reports/broken.json)。报告只供审计，核验时从[程序](examples/prefix.json)和[独立契约](examples/sum.json)重新生成 Lean 目标，不接受报告中的结论作为证明。

## 2. 机器检查了什么

[核心语义](ORProof/Core.lean)把自然数向量表示为 `List Nat`。状态从 $(i,a)=(0,0)$ 开始。每步先判断守卫，再从同一个旧状态读取两个更新表达式。非法读取产生 `fault`，步数用尽仍未返回则保留 `next`。`Obligations.sound` 从初始化、初始预算和每步进展推出总正确性。

[前缀证明](ORProof/Prefix.lean)给出不变量 $i\le n$ 和 $a=\sum_{j<i}x_j$，递减量为 $n-i$。对任意自然数列表，进入循环体必有 $i<n$，至多调用 $n+1$ 次 `step` 就会返回全体元素之和。最后一次调用负责返回，空向量也有一次调用。

[翻译器](program.py)接受固定字段、自然数字面量、读取、加法和三种守卫。输入向量的元素没有 64 位限制。程序中的数字常量限于 $[0,2^{64})$，加法表达式最多嵌套 32 层。契约允许 `sum` 和 `length`，当前证明只覆盖前者。

[核验器](f0.py)生成具体构造项 `submitted` 和 `requested`，让 Lean 将 `ORProof.certifiedPrefix` 核对到 `Certificate submitted requested`。再从这个证明推出 `checkedCorrect` 和 `checkedSafe`。[公理检查](ORProof/Audit.lean)遍历内核声明的传递依赖，只允许 `propext`、`Quot.sound` 和 `Classical.choice`。本例实际依赖前两项。

## 3. 根据失败报告修复

[故障程序](examples/broken.json)在 `/program/update/acc` 原样写回累加器。输入 `[1]` 时，第一次更新得到 0，期望值为 1。保持宿主契约和输入域不变，将该字段改回 `["+", "acc", "xs[i]"]` 后重验。[测试](test_f0.py)根据报告路径修改副本，再核对新目标身份和核验结果。

交换加法操作数也会使现有证明无法直接复用。这时没有观察到反例，状态仍为 `open`。只有核验通过才记为 `accepted`。测试还覆盖删除递增、错误边界、更换后置条件、缺失分支、同名错误定理、占位证明和未批准公理。

## 4. 可选 Mathlib 扩展

[Mathlib 扩展](bridge/Bridge.lean)组合循环正确性和 Mathlib 的 `List.Perm.sum_eq`，证明输入任意重排后运行结果相同。P1 新增实区间 $(0,1]$ 下确界未取得的定理。依赖由[独立清单](bridge/lake-manifest.json)固定。以下命令需要 Lake 可执行文件在 PATH 中。首次运行需要下载依赖。若 Windows 自带 tar 无法输出 UTF-8，可在当前会话优先使用 Git for Windows 的 `usr/bin`。

```powershell
Push-Location -LiteralPath .\formal\bridge
lake exe cache get Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Data.Real.Basic Mathlib.Order.Bounds.Basic Mathlib.Algebra.Order.Field.Basic
lake build Bridge
Pop-Location
```

## 5. 信任边界

Lean 检查的是生成的程序项。JSON 读取及构造项编码仍需信任，Python 解释器与 Lean 解释器仅对照了七组具体输入，执行器细化证明保持开放。修改证明、工具链或翻译器后应重新运行核验。样例没有覆盖通用优化算法、理论发现或工业实例。
