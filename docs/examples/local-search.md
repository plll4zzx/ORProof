# 旅行商局部搜索

> 写作日期：2026-12-20
>
> 范围：用两条起始路线和一个限额运行检查局部最优性的边界。

以下命令从仓库根目录运行。环境和工具链见[命令指南](../guides/commands.md)。

## 1. 更换起点，保持邻域不变

[五城市模型](../../examples/search/tour.json)固定城市 0 为起点，费用包括回到起点的边。合法动作反转一段路线。按[邻域契约](../../examples/search/two_opt.json)检查最终中心的所有合法邻居。

```powershell
python -B -m library.two_opt --pricing symmetric
python -B -m library.two_opt --start examples/search/local.json
```

默认路线费用从 37 降至 35，再降至 34。另一条路线停在 35。两者在本邻域都没有严格改善动作。费用 34 的路线就是反驳费用 35 的路线全局最优的见证。

## 2. 区分预算停止与邻域查尽

```powershell
python -B -m library.two_opt --budget 7
```

查看 `evaluated`、`local` 和当前中心。只检查上一个中心的邻居不能推出新中心局优。对称距离下的局部费用公式还需检查距离对称性。完整负例与独立重放见[区段反转记录](../legacy/p4/two-opt.md)。
