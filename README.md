# ORProof

> 写作日期：2026-12-23
>
> 版本：v0.1.0-alpha 本地研究预览

**一个优化算法在样例上给出了最优解，换一批输入还能保证最优吗？**

ORProof 是面向 Agent 的运筹优化研究语言。用同一份问题和数学契约比较不同算法，找出反例，再让 Lean 核验定型程序对所有合法输入的保证。

## 1. 运行第一个实验

下载并解压完整源码，在仓库根目录使用 Python 3.11 运行。这个实验只依赖标准库，无需安装求解器或 Lean。

```sh
python -B -m frontends.demo
```

已有 25 单货物，每批能装 3 单。现在又来了 3 单，在不增加批次的前提下最多能接几单？现有 9 批有 27 个位置，答案为 2。三个程序在这道题上都答对了。

把原订单数从 0 取到 40，把追加需求从 0 取到 4，逐一检查每次返回的决策。

Table 1-1. 同一模型和最优契约下的有限输入实验。

| ORProof 程序 | 样例接收量 | 通过检查 | 反例 | 指令总数 |
| --- | ---: | ---: | ---: | ---: |
| [分批扩容](examples/p7/spare/batch.orp) | 2 | 205/205 | 0 | 3,500 |
| [反向扣减](examples/p7/spare/residual.orp) | 2 | 205/205 | 0 | 4,925 |
| [故意少接一单](examples/p7/spare/withhold.orp) | 2 | 164/205 | 41 | 4,925 |

最小反例是原订单和追加需求各 1 单。第三个程序返回 0，实际上能接 1 单。用 `python -B -m frontends.demo --json` 查看全部反例。指令数是这些输入上的执行计数，不能直接换算成运行时间。

## 2. 从样例到数学证明

下面是[反向扣减程序](examples/p7/spare/residual.orp)的循环。每次扣除一整批，剩余量保持非负，并与已用批次数一起还原原订单数。

```text
while 3 <= rest invariant 0 <= rest invariant rest + 3 * used == n decreases rest
  update rest = rest - 3
  update used = used + 1
```

按照[预览版指南](docs/guides/preview.md)使用 Lean 4.19.0 核验三个程序。前两版共用[证明入口](library/p7/ScalarWhile.lean)，无需为各个算法编写专用 Python 核验器。第三版的样例最优，程序族最优性未获证明。

当前公开示例覆盖有限整数决策和特定标量循环。Lean 结论针对定型栈程序。原文解析、定型和宿主解释器的全输入对应仍有待验证。预览版不代表 M1 或 M2 正式签收，不用于生产决策。

## 3. 继续探索

- [快速体验与实验复现](docs/guides/preview.md)说明怎样核对输入、证明和反例。
- [项目介绍](ORProof.md)列出调度、背包、近似算法和公开基准。
- [Agent 指南](docs/guides/agent.md)说明如何提交修订和重验受影响的结论。
- [开发状态](docs/development-status.md)记录各版证据、已知限制和待验事项。
- [文档索引](docs/README.md)列出需求、架构、详细设计与验收计划。

## 4. 恢复历史验收环境

只有复现原 Windows 验收环境时才需要这一步。完整克隆仓库，准备 Git、64 位 Python 和可运行 Conda 的 PowerShell。先阅读[换机指南](docs/guides/commands.md#11-在新电脑恢复工作区)，再运行以下命令。

```powershell
.\scripts\setup.ps1
.\scripts\doctor.ps1
.\scripts\verify.ps1
```

冻结候选 M1 的状态仍为 `PENDING`。开发交接见 [AGENTS.md](AGENTS.md)。
