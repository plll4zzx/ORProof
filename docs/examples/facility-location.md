# 容量选址的上下界与一维选址的算法保证

> 写作日期：2026-12-22
>
> 范围：从流证书恢复开仓决策，分清可行费用、全域下界和剩余证明目标。另用一维选址验证固定核验器后的近似和精确算法。

以下命令从仓库根目录运行。环境和工具链见[命令指南](../guides/commands.md)。

## 1. 先检查小例，再取得公开输入

```powershell
python -B -m unittest tests.test_p7_facility tests.test_p7_merge
```

公开实验另需按[数据获取说明](../legacy/p7-public/facility.md#6-复现和负例)准备 `.tools/cap41.txt`。核对摘要后在干净副本中运行。`--extended` 使用单独的追加预算，原试验的达标状态保持不变。

```powershell
python -B -m tests.p7.facility .tools/cap41.txt | ConvertFrom-Json | Select-Object lower,upper
python -B -m tests.p7.facility .tools/cap41.txt --extended | ConvertFrom-Json | Select-Object lower,upper
```

## 2. 找出证明进展的来源

主试验 31 个流节点给出可行费用 1,040,444.375 和下界 1,035,302.45。追加实验使用 61 个节点，费用不变，界提高到同一数值。先核对恢复方案，再检查所有分支覆盖和叶子证据。完成这两件事才能确认最优。

不同尝试可以分别提供更好的解和更强的界。合并时须回到同一原问题、换回原单位并计入所有尝试。不能仅凭九个费用变体的结果决定其他网络的策略。参见[两次启动的固定预算对照](../legacy/p7-public/facility-selection.md)与[跨网络结果](../legacy/README.md#8-公开选址实验的收尾记录)。

## 3. 单独检查 Lean 回执

先按[原模型证明](../legacy/p7-public/facility.md#9-怎样在-lean-中证明原整数模型的最优性)准备两份流报告。

```powershell
python -B -m tests.p7.shipping .tools --replay tests/p7/receipts/ship-cap41.json
```

Lean 结论覆盖生成的整数模型和该实例，输入翻译与算法族终止性仍需单独核对。

## 4. 固定核验器后接入一维选址

**问题。** 两个客户的坐标 $a,b$ 可以是任意整数，站点只能选在 0 到 7 的整数位置。目标是最小化最远服务距离

$$
R(x)=\max(|x-a|,|x-b|).
$$

[程序](../../examples/p7/location/location.orp)将第一个客户投影到可选区间，取 $x=\min(\max(a,0),7)$。它不需要知道另一个客户的位置就能确定站点。两位客户在 1 和 7 时，程序取 1，最远距离为 6。取 4 的最远距离为 3，说明二倍保证无法再收紧。

**证明。** 对任意站点 $y$，投影点 $x$ 在 $a$ 和 $y$ 之间。于是 $|x-a|\le |y-a|\le R(y)$ 且 $|x-y|\le |a-y|\le R(y)$。三角不等式给出 $|x-b|\le |x-y|+|y-b|\le 2R(y)$，故 $R(x)\le 2R(y)$。该论证也适用于两点重合、客户在区间外和最优值为零。[Lean 引理](../../library/p7/LocationSource.lean)允许任意非空整数区间。程序和实例另按[原问题](../../examples/p7/location/problem.json)的区间核对。

**怎样接入新算法。** 固定 `8220400` 的核验器和[基线](../legacy/README.md#153-从契约生成近似保证)。先提交[任务](../../examples/p7/location/task.json)、算法及数据，按[近似保证入口](../guides/commands.md#26513-核验近似保证)预览自动生成的 `typedGoal`。再给出数学引理、定型程序的执行证明和[证明包](../../library/p7/LocationFamily.json)。入口按契约选择证明义务，不需要识别选址、投影或算法名。证明包包含可执行 Lean 文件，须先审阅并独立保存摘要。

```sh
dir=$(mktemp -d .tools/location.XXXXXX)
pin=d997097d9a3bf853d4adf58c080ec5a0cf1c77d645abd4865319fc16c1904918
for name in task capped-task; do
  file=examples/p7/location/$name.json
  python -B -m frontends.family_evidence goal "$file" --baseline "${ORPROOF_BASELINE:?}" --report "$dir/$name-goal.json"
  python -B -m frontends.family_evidence run "$file" --baseline "$ORPROOF_BASELINE" --profile LocationFamily.json --profile-pin "$pin" --report "$dir/$name.json"
done
```

分别保存两次 `run` 的摘要，按[重放命令](../guides/commands.md#26513-核验近似保证)替换文件名、证明包和各自的摘要。检查 `typed_family` 和 `failed_declarations`。进程正常退出只表示完成了记录。

**拒绝路径。** [修改版](../../examples/p7/location/capped.orp)把上限 7 改成 6。两版在客户位于 1 和 7 时仍返回同一站点，实例证明均通过。质量命题正文保持不变，程序身份和证明义务编号变化。修改版的 `sourceRatio` 无法证明返回点与投影相同。当 $a=b=7$ 时，原程序的最远距离为零，修改版为 1，违背所有有限倍数的乘性保证。这里检验已知公开问题的接入，不计入独立未见题。

### 4.1 直接证明原契约为假

未能证明 `typedGoal` 时，还需检查程序有错还是证明不完整。对修改版，两个客户重合在可选位置 $a$ 时，比较站点 $y=a$ 的费用为零，因此满足契约的报告必须返回 $a$。在 $a=7$ 处重建修改版的实际指令，Lean 化简得到返回值 6。两条结论矛盾，故可直接证明 `¬ sourceGoal`。

把下面的 Lean 片段保存为 `$dir/Negation.lean`。证明只使用预览中给出的原始契约、按定型键解码的程序和栈语义，无需运行候选证明包。

```lean
namespace ORProof.FamilyTask
open StackMachine

/-- At two coincident customers inside the interval, every accepted
    report must place the facility exactly at their coordinate. -/
theorem fixedPoint (h : typedGoal) (a : Int) (ha : 0 ≤ a ∧ a ≤ 7)
    (r : Report) (ok : check ⟨[[a],[a]], submitted.procs⟩ r = true) :
    r.answer = [[a]] := by
  obtain ⟨s,_,⟨x,answer,_,quality⟩,unique⟩ := h a a
  have tight := (quality a ha).2
  have eq : x = a := by omega
  rw [← unique r ok, answer, eq]

theorem refuted : ¬ sourceGoal := by
  rw [aligned]
  intro h
  let m : Program := ⟨[[7],[7]],submitted.procs⟩
  have actual : ∃ s e t, start m = some s ∧ step m s = some (e,t) ∧
      t.stack = [] ∧ t.answer = some [[6]] := by
    exact ⟨_,_,_,rfl,rfl,rfl,rfl⟩
  obtain ⟨s,e,t,initial,edge,done,ans⟩ := actual
  let r : Report := ⟨[e],[[6]],t.account⟩
  have cert : Certified m r := ⟨s,t,initial,.cons edge (.nil _),done,ans,rfl⟩
  have eq := fixedPoint h 7 (by decide) r ((StackMachine.exact m r).mpr cert)
  exact (by decide : ([[6]] : List Cell) ≠ [[7]]) eq

end ORProof.FamilyTask
run_cmd ORProof.audit `ORProof.FamilyTask.fixedPoint
run_cmd ORProof.audit `ORProof.FamilyTask.refuted
```

沿用第 4 节的预览路径，在仓库根目录运行。

```sh
python -B - "$dir" <<'PYTHON'
import json, pathlib, sys
d = pathlib.Path(sys.argv[1])
proof = (d / "Negation.lean").read_text(encoding="utf8")
for name, output in (("capped-task", "Refute"), ("task", "Control")):
    goal = json.loads((d / (name + "-goal.json")).read_bytes())
    (d / (output + ".lean")).write_text(goal["source"] + "\n" + proof, encoding="utf8")
PYTHON
(cd formal && lake env lean "../$dir/Refute.lean")
```

检查 `fixedPoint` 和 `refuted` 两条声明的公理记录。再单独执行下列命令。正确程序在坐标 7 返回 7，无法证明返回 6，预期非零退出。该反证独立于程序族报告。保留修改版的原始 `open` 记录。

```sh
(cd formal && lake env lean "../$dir/Control.lean")
```

## 5. 共用一套自动证明策略

第 4 节给出手工数学引理和程序证明。现在把程序交给[通用执行策略](../language/proofs.md#229-按实际执行路径自动构造证明)，检验更换控制流后能否直接获得全输入定理。先审阅[近似证明包](../../library/p7/LocationAuto.json)和[最优证明包](../../library/p7/CenterAuto.json)固定的 Lean 文件，按[清单 153](../legacy/README.md#153-从契约生成近似保证)设置 `ORPROOF_BASELINE`。

### 5.1 哪些修改保留近似保证

[直接投影](../../examples/p7/location/location.orp)、[调用过程](../../examples/p7/location/branch.orp)与[逐步移动](../../examples/p7/location/loop.orp)共享问题、分析、近似契约和证明包。三者都返回区间内离第一个客户最近的点。过程有两个提前返回出口，循环按实际输入执行零至七次更新。

[分支修订](../../examples/p7/location/branch-changes.json)只修改过程。样例中两个客户位于 1 和 7，四版均返回 1，均有实例证明。设第一位客户的位置为 $a$。

Table 5-1-1. 分支修订对二倍近似的影响。

| 版本 | 对过程的修改 | 当两位客户均在 8 时 | 全输入结果 |
| --- | --- | --- | --- |
| 初始 | 当 $a>7$ 时返回 7 | 费用 1 | 已证 |
| 第一次 | 当 $a>7$ 时返回 6 | 费用 2 | 已证 |
| 第二次 | 当 $a>7$ 时返回 5 | 费用 3 | 质量条件未通过 |
| 第三次 | 恢复返回 7，另要求所有返回值至多为 6 | 违反过程后置条件 | 无法证明合法执行 |

第一次修改仅在 $a>7$ 时改变答案。对任意合法站点 $y$，若 $y\le6$，则 6 在 $y$ 与 $a$ 之间。若 $y=7$，则 $|6-y|=1\le |a-y|$，且 $|a-6|=|a-y|+1\le2|a-y|$。两种情况下，第二位客户的服务距离均至多为 $|6-y|+|y-b|\le2R(y)$。这一修改仍有二倍保证。第 4.1 节的错误版本在 $a=7$ 时也返回 6，结论不同。

```sh
dir=$(mktemp -d .tools/auto.XXXXXX)
src=examples/p7/location
pin=c6cac2473e0663115cb9621148195b09eeabfbfd30e5c21c54e4eb00add55adf
python -B -m frontends.family_evidence run "$src/branch-task.json" --changes "$src/branch-changes.json" --baseline "${ORPROOF_BASELINE:?}" --profile LocationAuto.json --profile-pin "$pin" --report "$dir/branch.json"
python -B -m frontends.family_evidence run "$src/loop-task.json" --baseline "$ORPROOF_BASELINE" --profile LocationAuto.json --profile-pin "$pin" --report "$dir/loop.json"
```

分别保存摘要。第一份报告的 `typed_family` 应依次为 `proved`、`proved`、`open`、`open`，第二份为 `proved`。比较四版 `approximation.statement` 和 `approximation.obligation`，前者相同，后者随程序与修订变化。最后两版没有获得任何族结论。具体反例来自另行执行，不能仅凭自动策略失败断言算法为假。

### 5.2 不增加证明代码的精确算法

固定 `8ce0a62` 的策略与宿主，换成[最优契约](../../examples/contracts/family_optimal.json)。[精确算法](../../examples/p7/location/center.orp)从最左端出发，在 $x<7$ 且 $2x+1<a+b$ 时右移一步。由

$$
2R(x)=|a-b|+|2x-a-b|
$$

可知，继续右移恰好对应下一点更接近中点。等距时停在靠左的位置。算法不使用除法，对负坐标也成立。提交 `b307b62` 只增加两份 ORProof 程序和三份 JSON 声明。其证明包与双产品最优算法引用相同的 Lean 源文件。

```sh
pin=3c09837aa8a66ef8dffc2ddfa688622e1eb0aca8f1bc1048ba831fa0b4d45074
for name in center early; do
  python -B -m frontends.family_evidence run "$src/$name-task.json" --baseline "$ORPROOF_BASELINE" --profile CenterAuto.json --profile-pin "$pin" --report "$dir/$name.json"
done
```

[早停版](../../examples/p7/location/early.orp)最多走到 6。两版在样例中都返回 4，最远距离为 3。两位客户都在 7 时，早停版产生费用 1，最优值为 0。全输入最优性只对原版成立。将每条命令的 `run` 换成 `replay`，其余参数保持不变，再追加 `--expect` 和对应的独立摘要即可重放。用下列命令复核证明搜索轮数、错误契约和不同实现。

```sh
python -B -m unittest -v tests.test_p7_stack_proof
```

### 5.3 只换程序能否从扫描改成二分查找

**可以。** 在提交 `64985ca` 固定核验器后，`fef1e8e` 只增加[扫描程序](../../examples/p7/location/seek.orp)、[任务](../../examples/p7/location/seek-task.json)和[两次修订](../../examples/p7/location/seek-changes.json)。沿用上一节的原问题、最优契约、[证明包](../../library/p7/CenterAuto.json)和自动策略。没有为二分查找增加 Python 分派或 Lean 引理。

两位客户的位置 $a,b$ 可以是任意整数。站址限定在整数 $0$ 到 $7$。目标是最小化最远距离，等距时允许任一最优解。主程序把 $s=a+b$ 交给过程 `Seek`。授权修改的只有该过程，保留参数、返回类型、可见数据和可用指令的限制。

初版从零逐点右移。第二版按 $4,2,1$ 的顺序试探步长 $d$。每次只在 $2(x+d)\le s$ 时把 $x$ 增加 $d$。三个步长分别决定结果的三个二进制位。若 $s<0$，所有试探均失败，返回零。其余情形得到不超过中点的最大可选整数。由上一节的距离公式，这个站址最优。第三版删掉步长一，无法到达奇数站址。

Table 5-3-1. 同一任务的三版记录，样例取 $a=1,b=7$。

| 过程 | 返回位置 | 执行步数 | 读取 | 比较 | 任务义务 | 局部证明目标 | 全输入最优性 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 逐点扫描 | 4 | 13 | 35 | 17 | 29 | 5 | 已证 |
| 二分查找 | 4 | 8 | 13 | 5 | 33 | 8 | 已证 |
| 漏掉步长一 | 4 | 7 | 11 | 4 | 29 | 4 | 未证 |

**为什么保留失败版？** 两位客户都在 7 时，第三版返回 6，最远距离为 1，选 7 可以达到零。[回归测试](../../tests/test_p7_family_reuse.py)枚举 $a,b\in\{-4,\ldots,11\}$ 和全部八个站址，分别发现 0、0、124 组非最优结果。枚举只核对有限范围。前两版的全输入结论来自 Lean 对定型栈程序的证明，样例步数仅描述这一次运行。

按[增量核验命令](../guides/commands.md#26516-对照公共引理和逐版定理)重放。第二版重新生成 33 项任务义务，移除原循环和出口的 5 个局部目标，引入 8 条分支路径的出口目标。复用 `complete`、`advance`、`finish`，重证实际编码、样例报告和最优性。第三版的 `sourceOptimal` 失败，前一版对终止、出口覆盖、可行性及质量的连接全部撤销。

第三版的四个局部目标仍然全部通过。过程的后置条件只保证返回值在 $0$ 到 $7$ 之间。要发现删步造成的质量损失，必须保留原问题的最优性要求，并与每一个可选站址比较。
