# 容量选址的上下界和一维选址的近似保证

> 写作日期：2026-12-22
>
> 范围：从流证书恢复开仓决策，分清可行费用、全域下界和剩余证明目标。另用一维选址验证固定核验器后的算法接入。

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
