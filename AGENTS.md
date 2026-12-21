# ORProof 开发交接

> 写作日期：2026-12-22
>
> 范围：新电脑接手开发、冻结候选、验收证据与当前工作边界。

## 1. 先确认任务和版本

ORProof 是面向 Agent、以数学保证驱动的运筹优化研究语言。研究过程从原问题与保证出发，反推可用方法与证明前提，构造候选并重验。Lean 负责数学核验，ORProof 负责建模、算法、来源和证据管理。区分实例结论、程序族定理、实现对应与实验表现。

按[文档索引](docs/README.md)的权威顺序阅读[需求](docs/requirements.md)、[架构](docs/architecture.md)、[详细设计](docs/detailed-design.md)、[验收计划](docs/implementation-plan.md)和[开发状态](docs/development-status.md)。写 Markdown 遵循[仓库内的格式规范](docs/guides/doc-format.md)。优先更新已有文档，保留 docs 根目录六份核心文档。

用 `git status -sb` 和 `git worktree list` 核对工作区。日常从集成后的 main 开新分支。评审历史在 `review/m1-bcee359`，冻结候选在 `fix/m1-branch-client`。保留 `wip/m3-session-budget` 的独立实验，避免将其混进 M1。

## 2. 复现当前状态

按[换机指南](docs/guides/commands.md#11-在新电脑恢复工作区)完整克隆仓库，执行以下命令。

```powershell
.\scripts\setup.ps1
.\scripts\doctor.ps1
.\scripts\verify.ps1
```

M1 冻结提交为 `bcee35988864dc4b3b4f9e65c129322ebd96f443`。截至交接，主入口在此提交上有 104 条通过、36 条待验，状态为 `PENDING`。查看本次生成的 `verdict.json` 中的 `unresolved`、`items` 和 `binding`。历史回归有 902 项通过，当前检出版本的回归应另行记录。

## 3. 继续开发时

- 根据用户当前指令决定是否继续开发。此前的长期开发目标已暂停。S17 的 Linux 整棵进程树内存硬限制测试仍暂停，不创建控制组或执行提权操作。
- 恢复 M1 时先核对 R02 的可达分支定义域义务、R22 的数学依赖和翻译信任、R44 的独立未见题验证和 Q04 的资源记录。其余待验项按计划逐条核对适用性。独立评估题应在冻结后选定。
- 保留原始输入、任务、修订及证据身份。提交新候选时使用新路径和独立摘要，禁止把旧候选的通过记录直接算给新版本。更改受保护源码后先检查差异，按[基线说明](docs/legacy/README.md)做版本迁移，保留前一版清单和拒绝错误重放的测试。
- 每次交付报告所改内容、实际运行的测试和未覆盖的范围。重要验收保留正例、拒绝路径和独立复核。禁止通过降低标准、删除失败记录或改写冻结历史获得通过。
