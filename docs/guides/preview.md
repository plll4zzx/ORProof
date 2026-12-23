# ORProof v0.2.0-alpha 快速体验

> 写作日期：2026-12-23
>
> 范围：从完整源码运行容量实验，比较有限输入检查和程序族证明。所有命令从仓库根目录执行。

## 1. 三个程序，同一个问题

使用 Python 3.11。在 macOS 或 Linux 上，如果命令名为 `python3`，请相应替换下文的 `python`。如果只想运行实验，无需联网、安装 Python 包、配置 Conda 或运行历史验收脚本。

```sh
python -B -m frontends.demo
```

[模型](../../examples/p7/spare/problem.json)有两个自然数输入。$n$ 为已有订单数，$q$ 为追加需求。每批有三个位置，不能增加批次。最多可以接收多少追加订单？可行决策为整数 $x\in[0,2]$，满足 $x\le q$ 和 $n+x\le3\lceil n/3\rceil$。原契约要求对所有输入都返回最优解。

- [分批扩容](../../examples/p7/spare/batch.orp)从空批次开始，根据剩余需求每次增加一批或四批。
- [反向扣减](../../examples/p7/spare/residual.orp)从原订单数开始，每次扣除三个，直到不满一批。
- [少接一单](../../examples/p7/spare/withhold.orp)保留了反向扣减循环，却在部分出口把追加需求减了一。它是专门保留的错误对照。

演示通过标准任务入口编译源文，用同一运行时逐一检查 $0\le n\le40$ 和 $0\le q\le4$ 的全部组合。`checked` 表示通过有限实例检查的数量。`failures` 记录实际反例。`steps` 汇总全部 205 次执行的指令数，包括反例。它不包含编译、核验或启动成本。`not_run` 表示本次没有调用 Lean。

## 2. 查看第一个反例

```sh
python -B -m frontends.demo --json
```

读第三个程序的 `counterexamples`。当 $n=q=1$，一批中有两个空位，追加需求只有一单。接一单优于程序返回的零单。展示反例属于实验的预期结果。命令成功退出表示实验跑完，不能据此判定三个算法全部正确。

需要存档时，把输出放在仓库外或根目录下的 `.tools/` 中。源码核验会检查未跟踪的新文件。不要将临时报告写入源码目录。

## 3. 用 Lean 复核全输入保证

需要 Lean 4.19.0 和该工具链附带的 Lake，版本见[工具链声明](../../formal/lean-toolchain)。执行前使用可信的完整源码副本，并从独立保留的发布记录核对[源码清单](../legacy/README.md#171-持久研究预算与同版复核)和[证明配置](../../library/p7/ScalarWhile.json)。此流程会在本机编译并运行 Lean 源码，只运行自己信任的版本。

```sh
lean --version
lake --version
python -B -m frontends.demo --prove 7e01d65256bb7a2ec1c56acdec3ec931a288ac5c44f7f3df8d80ee05cc40bdec
```

每个程序分别调用同一个[证明入口](../../library/p7/ScalarWhile.lean)，比较共享模块与独立进程从头核验的报告。首次运行包含构建耗时。计算过程中终端依次显示正在核验的程序名。附加 `--json` 可查看任务身份、报告摘要、失败声明与核验状态。

Table 3-1. 预览版的预期证据范围。

| 程序 | 样例最优性 | 定型程序族最优性 | 如何解释 |
| --- | --- | --- | --- |
| batch | proved | proved | 对任意合法输入证明退出和最优性 |
| residual | proved | proved | 算法和不变量改变，复用原证明源文重新证明 |
| withhold | proved | open | 未能证明程序族最优性，有限实验另有 41 个反例 |

`open` 单独出现时仅表示没有获得证明。原文解析、定型、宿主解释器与栈机器在所有输入上的对应仍有待验证。所有报告保留 `acceptance = open`。若需保存完整证据并按摘要重放，见[详细命令](commands.md#26522-从程序断言重建循环证明)。

## 4. 下一次实验

[整数时点选择](../../examples/p7/center/center.orp)更换了输入类型、优化方向和寄存器数量。它与容量任务共用六份 Lean 源文，任务及配置各自绑定。比较两份问题之前，先看[证明的适用边界](../language/proofs.md#2222-循环次数未知时怎样直接使用程序断言)。

尝试自己的问题时，从[统一任务](commands.md#260-编译修订和重放统一任务)开始。修改源文后需要更新任务中的文件摘要，不能沿用旧程序的回执。已知限制和其他实验见[开发状态](../development-status.md)。
