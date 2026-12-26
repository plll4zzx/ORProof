# ORProof 开发交接

> 写作日期：2026-12-26
>
> 范围：当前开发入口、代码职责、验收证据与历史重放。

## 核心开发原则

ORProof 为 Agent 提供具有数学保证的通用运筹优化研究语言和基础设施。Agent 负责研究决策、算法创新、数学猜想和证明构造。ORProof 负责表达、执行、生成证明义务、调用核验、反馈、修订和证据管理。Lean 核验数学证明，求解器执行优化计算。

- 先用已知算法和完整证明检查基础设施，再逐步撤去证明和算法。区分语言表达、基础设施、外部工具、预算和 Agent 能力，证据不足时保留未定。搜索失败或误选本身不能判定语言缺陷。
- 优先修复可复现的通用缺口。不得以新增特定算法模板、专用 Python 核验器或预设数学命题掩盖语言不足。区分可选的研究实验、候选生成与可信核验，遵守[设计分工](docs/architecture.md#15-研究决策和基础设施的边界)及[归因对照](docs/detailed-design.md#13-失败归因和对照输入)。
- 当前阶段为 [M4.16 通用研究基础设施](docs/implementation-plan.md#113-m416-通用研究基础设施)。M4.15 的 U1 至 U12 已有定向证据。冻结 Python 数学核验器，M4.7、M4.8 独立验收保留待办，M5 暂缓。S17 暂停，不创建控制组或执行该项提权操作。

## 1. 先确认任务和版本

ORProof 是面向 Agent、以数学保证驱动的运筹优化研究语言。研究过程从原问题与保证出发，反推可用方法与证明前提，构造候选并重验。Lean 负责数学核验，ORProof 负责建模、算法、来源和证据管理。区分实例结论、程序族定理、实现对应与实验表现。

按[文档索引](docs/README.md)的权威顺序阅读[需求](docs/requirements.md)、[架构](docs/architecture.md)、[详细设计](docs/detailed-design.md)、[验收计划](docs/implementation-plan.md)和[开发状态](docs/development-status.md)。写 Markdown 遵循[仓库内的格式规范](docs/guides/doc-format.md)。优先更新已有文档，保留 docs 根目录六份核心文档。

用 `git status -sb` 和 `git worktree list` 核对工作区。日常从 main 开短期分支。当前开发交接见 [handoff](docs/guides/handoff.md)。论文保留原历史版本的复现条件。用标签 `m1/review-b143f19` 复核评审历史，用 `m1/candidate-bcee359` 复现冻结候选。保留 `wip/m3-session-budget` 的独立实验，避免将其混进 M1。

## 2. 从当前入口开始

按[换机指南](docs/guides/commands.md#11-在新电脑恢复工作区)配置环境。在仓库根目录用 Python 3.11 运行。将环境变量 `ORPROOF_BASELINE` 设为[清单索引](docs/legacy/README.md#1-按阶段查阅)中“当前工程基线”的独立记录。首次执行看[程序检查与证明](docs/guides/agent.md#1720-统一检查执行和证明)，求解和证明另需对应的 Z3 与 Lean 工具链。

```sh
python -B -m orproof --help
python -B -m orproof task --help
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m checks.layout
python -B -m checks.trace --require-current
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_traceability
```

- 公开命令放在 `orproof/`。通用语义归 `core/`，解析与兼容命令归 `frontends/`，证明后端归 `formal/`，可复用引理和组件归 `library/`。
- 示例归 `examples/`，外部基准归 `benchmarks/`，研究对照归 `experiments/`，自动测试归 `tests/`，历史代码和证据索引归 `archive/`。按[目录职责](docs/guides/maintenance.md)选择位置。现有旧入口继续用于兼容，新功能按语义命名。
- 验收使用 `checks/`，先按[清单索引](docs/legacy/README.md)核对外部固定的摘要。上述命令只做定向检查，不能代替完整回归、独立验收或安全签收。

## 3. 交付与重放

- 保留原始输入、任务、修订及证据身份。提交新候选时使用新路径和独立摘要，禁止把旧候选的通过记录直接算给新版本。更改受保护源码后先检查差异，按[基线说明](docs/legacy/README.md)做版本迁移，保留前一版清单和拒绝错误重放的测试。
- 每次交付报告所改内容、实际运行的测试和未覆盖的范围。重要验收保留正例、拒绝路径和独立复核。禁止通过降低标准、删除失败记录或改写冻结历史获得通过。

[M1 换机记录](docs/legacy/milestones/m1-handoff.md)中的通过数量只适用于对应冻结候选。
