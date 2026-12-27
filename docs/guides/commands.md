# ORProof 命令与示例索引

> 写作日期：2026-12-27
>
> 范围：从符号模型到公开基准的重放入口。命令均从仓库根目录执行。

新程序使用 [orproof 统一命令](agent.md#1720-统一检查执行和证明)。[维护入口](maintenance.md)汇总依赖、版本与验收检查。下方带链接的章节标题通往相应专项命令。

## 1. 选择入口

要保留问题和保证、更换整份算法并自动选取 Lean 证明入口，请看[通用组件与自动核验](compose.md)。

运行前按[开发状态](../development-status.md)准备 Python、Lean 与求解器。优先按任务选入口。下文第 2 节是细分命令索引，指向阶段档案的链接保留各次实验的环境、计算过程和负例。

Table 1-1-1. 按要执行的任务选择入口。

| 要执行的任务 | 完整步骤 | 命令索引 |
| --- | --- | --- |
| 同一声明装配程序、契约与证明 | [统一任务](#260-编译修订和重放统一任务) | 2.60 |
| 区分共同决策与逐情景换解 | [共同排程](#261-核对共同排程) | 2.61 |
| 检查模型保留的语义和能力缺口 | [七类扩展](#262-检查七类扩展的语义) | 2.62 |
| 只核验已批准的合成输入 | [受限核验](#263-在受限环境中核验实例) | 2.63 |
| 核对九层和安全用例的实际运行结果 | [M1 核验](#264-汇总-m1-核验记录) | 2.64 |
| 核对第一个可行点和最优性 | [背包](../examples/knapsack.md) | 2.1 至 2.3、2.7、2.8、2.16 |
| 检查程序及数学保证 | [调度](../examples/scheduling.md)、[契约](../language/guarantees.md) | 2.5、2.6、2.9 至 2.15、2.43 |
| 检查模型重构、解恢复与求解器响应 | [生产排程](../examples/production.md)、[外部求解](backend.md) | 2.4、2.17、2.19、2.20、2.26、2.27、2.48、2.49 |
| 评价邻域、修改算法和组合证明 | [局部搜索](../examples/local-search.md)、[顶点覆盖](../examples/vertex-cover.md) | 2.18、2.21 至 2.25、2.28 |
| 接入 Agent | [机器协议](agent.md) | 2.29 至 2.32、2.44 至 2.47 |
| 复核最新研究 | [局部最优与向量赋值](agent.md#17620-对齐局部问题并重放向量赋值)、[定价下界](agent.md#17613-重放多层下界和局部分离实验) | Agent 指南 17.6.20、17.6.13 |
| 重放已冻结研究 | [归档版本](../legacy/README.md#10-文档路径与验收基线迁移)、[选址](../examples/facility-location.md) | 2.33 至 2.39 |

以下命令核对 `develop` 干净副本。主分支使用[清单 235 及其复核步骤](../legacy/README.md#235-主分支的独立文档输入)。历史命令中带有旧摘要时须使用对应版本。

```powershell
python -B -m checks.trace --require-current
python -B -m checks.freeze --expect 1c9b23359f1586eee5e585a8e2febc0e39e53f1b77140c9117ad9d308bf7529c
```

### 1.1 在新电脑恢复工作区

继续 M4.16 时先看[换机交接](handoff.md#1-接手结论)，确认分支、论文目录和[首次构建](handoff.md#31-核对版本和环境)。主线为 `main`，历史复现使用各自的提交。

在 Windows x64 上安装 Git、Conda 和 64 位 Python 3.9 或更高版本，推荐 Python 3.11。使用有仓库读取权限的账号完整克隆。保留 Git 历史，复核工具会从历史提交重建候选。以下命令在能找到 `conda.exe` 的 PowerShell 中执行，从准备存放仓库的父目录开始。

```powershell
git clone --branch develop https://github.com/plll4zzx/ORProof.git
Set-Location ORProof
.\scripts\setup.ps1
.\scripts\doctor.ps1
.\scripts\verify.ps1
```

首次安装在仓库中建立 `.venv`，按[求解器版本](../../requirements-backend.txt)安装 Z3。脚本优先使用版本匹配的 Lean 和 Lake，否则下载并校验 Lean 4.19.0 的 Windows 压缩包，约 479 MB。脚本按[输入登记](../../examples/miplib/p0033.json)下载并校验 MIPLIB 的 p0033。单独恢复输入可运行 `.\scripts\benchmark.ps1`。环境变量仅在脚本子进程内生效。

**历史复核依赖 Python 的完整构建标识。** 冻结候选将解释器版本和源码摘要计入工作区身份。用 3.9.13 代替原版 3.9.12 会导致 S11 和 S15 身份校验失败。若开发环境与原构建不同，脚本通过 Conda 按[安装清单](../../scripts/m1-python-win64.txt)从 Anaconda 仓库恢复 `.tools/m1-runtime`。此环境仅供重放 `bcee359`，日常开发、Lean 核验和当前源码回归继续使用 `.venv`。若已使用原构建，脚本直接复用。

离线时需预先缓存清单中的 Conda 包，并在当前 PowerShell 中设置 `$env:CONDA_OFFLINE = 'true'`。下例假定同级的 `offline` 目录已有官方 Lean 压缩包、原始 p0033 压缩文件和 Windows x64 的 Z3 安装包。可用 `python -m pip download --only-binary=:all: -r requirements-backend.txt -d ..\offline\wheels` 提前准备安装包。需要指定解释器时，首次安装传入 `-Python` 和解释器完整路径。

```powershell
.\scripts\setup.ps1 -LeanArchive ..\offline\lean-4.19.0-windows.zip -Wheelhouse ..\offline\wheels -P0033 ..\offline\p0033.mps.gz
```

环境诊断检查 Git 历史、工具版本、输入和归档。快速复核检查当前源码清单、需求索引、迁移测试，重放 Lean 定理并重建冻结结论。每次输出到新的 `.tools/verify-*` 目录。查看 `verdict.json` 中的提交、待验项和计数。冻结候选 `bcee359` 应显示 104 条通过、36 条待验及 `PENDING`。复现此状态后可按[交接说明](../../AGENTS.md)继续工作。

当前主测试使用 Python 3.11。历史作业车间回执单独绑定 Windows CPython 3.9.12 的原始构建。若主解释器不同，在上述快速复核后，用[当前清单](../legacy/README.md#234-研发方案与文档入口)运行以下 PowerShell 命令。先设置 `ORPROOF_BASELINE`，并确保 Lean 工具链的 `bin` 在 `PATH` 中。原生执行测试在 Windows 使用 Lean 随附的 Clang 或 MinGW GCC。

```powershell
$historical = Resolve-Path .tools/m1-runtime/python.exe
python -B -m checks.regression --require-current --by-module --expect $env:ORPROOF_BASELINE --jsp-python $historical --output .tools/regression-234.json
```

若原始构建位于其他目录，将第一行改为实际位置。每次使用新输出路径。只有 `tests.test_p7_jsp_replay` 使用该解释器。模块及测试名称由主解释器统一发现，结果缺项、版本不符或执行期间文件变化都不能通过。选项省略时全部使用主解释器。

完整回归另用 `.\scripts\verify.ps1 -Full`，耗时较长。新结果只适用于当前检出版本。若源码检查报告漂移，先执行 `.\.venv\Scripts\python.exe -B -m checks.freeze`，检查版本差异和额外文件。Git 忽略的 `.md/` 预览缓存也会进入源码核对，可在干净副本复验。不要复制旧电脑的虚拟环境、构建缓存、会话数据库、凭据或崩溃转储。可选的 Mathlib 桥接环境见[形式化说明](../../formal/README.md)。Windows 恢复流程不启动 WSL，S17 的 Linux 进程树内存限制测试仍暂停。

**macOS 开发环境。** 在 Apple Silicon 上使用 Python 3.11 虚拟环境，将 Lean 4.19.0 的 `bin` 加入 `PATH`。三个 PowerShell 脚本分别调用 `python -I -B -X utf8 scripts/portable.py` 的 `setup`、`doctor` 和 `verify` 子命令。三者均要求历史 Windows 解释器。本机可以分别核对源码、运行回归和重放 Lean 声明，不能将这些结果登记为 Windows 历史重放成功。

若 [Mathlib 桥接](../../formal/README.md#4-可选-mathlib-扩展)的原生缓存程序在 macOS 上报告 `SG_READ_ONLY` 错误，在已有依赖源码及缓存工具构建产物的 `formal/bridge` 目录中改由 Lean 解释器运行同一工具。

```sh
MATHLIB_CACHE_DIR="$PWD/../../.tools/mathlib-cache" lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Data.Real.Basic Mathlib.Order.Bounds.Basic Mathlib.Algebra.Order.Field.Basic
lake build Bridge
```

## 2. 当前开发入口

在新副本第一次执行 [M4.16 对象程序](agent.md#1741-递归遍历与显式栈)之前，在仓库根目录用 PowerShell 构建所需的 Lean 模块。默认构建可能缺少 `ORProof.Expected`，此时检查 `lean.log` 的首条模块导入错误。

```powershell
Push-Location formal
try {
    lake build ORProof ORProof.Expected ORProof.StackDecode ORProof.Semantics ORProof.FamilyCost ORProof.StackPaths
} finally {
    Pop-Location
}
```

在项目根目录运行以下命令可重建证明目标，并检查程序、契约和证明变更后的诊断。工具链、重放报告与信任边界见 [F0 指南](../../formal/README.md)。

```powershell
python -B formal/f0.py
python -B formal/test_f0.py
```

### [2.1 P1 符号模型](reference/programs.md#21-p1-符号模型)

### [2.2 从两个入口检查背包决策](reference/programs.md#22-从两个入口检查背包决策)

### [2.3 独立契约和定理核验](reference/programs.md#23-独立契约和定理核验)

### [2.4 排程模型对照和知识检索](reference/programs.md#24-排程模型对照和知识检索)

### [2.5 分析任务与系数下界](reference/programs.md#25-分析任务与系数下界)

### [2.6 编写并重放算法](reference/programs.md#26-编写并重放算法)

### [2.7 完整搜索与限额搜索](reference/programs.md#27-完整搜索与限额搜索)

### [2.8 计算成本与动态规划](reference/programs.md#28-计算成本与动态规划)

### [2.9 在线决策和外部能力](reference/programs.md#29-在线决策和外部能力)

### [2.10 循环族证明](reference/programs.md#210-循环族证明)

### [2.11 双机调度族上界](reference/programs.md#211-双机调度族上界)

### [2.12 导出与实现对应](reference/programs.md#212-导出与实现对应)

### [2.13 定理依赖和撤销](reference/programs.md#213-定理依赖和撤销)

### [2.14 程序上界与算法类下界](reference/programs.md#214-程序上界与算法类下界)

### [2.15 搜索证书与区域推理](reference/programs.md#215-搜索证书与区域推理)

### [2.16 背包的两种精确算法](reference/programs.md#216-背包的两种精确算法)

### [2.17 LP 对偶证书与整数节点](reference/programs.md#217-lp-对偶证书与整数节点)

### [2.18 区段反转与旅行商局优](reference/programs.md#218-区段反转与旅行商局优)

#### [2.18.1 核对邻域修订与早停](reference/programs.md#2181-核对邻域修订与早停)

#### [2.18.2 核对单坐标局部改进](reference/programs.md#2182-核对单坐标局部改进)

### [2.19 问题变换与解恢复](reference/programs.md#219-问题变换与解恢复)

### [2.20 外部求解与数值恢复](reference/programs.md#220-外部求解与数值恢复)

### [2.21 分支线性证书与程序保证](reference/programs.md#221-分支线性证书与程序保证)

### [2.22 保证驱动的参数推导](reference/programs.md#222-保证驱动的参数推导)

### [2.23 结构补丁与反例筛选](reference/programs.md#223-结构补丁与反例筛选)

### [2.24 冻结选型与留出评价](reference/programs.md#224-冻结选型与留出评价)

### [2.25 联合搜索与原问题复验](reference/programs.md#225-联合搜索与原问题复验)

### [2.26 分配模型检索与重构](reference/programs.md#226-分配模型检索与重构)

### [2.27 共享预算与协同求解](reference/programs.md#227-共享预算与协同求解)

### [2.28 从反例到紧性证明](reference/programs.md#228-从反例到紧性证明)

### [2.29 Agent 修订协议](reference/programs.md#229-agent-修订协议)

### [2.30 增量重验与会话恢复](reference/research.md#230-增量重验与会话恢复)

### [2.31 仅用结构化协议修复程序](reference/research.md#231-仅用结构化协议修复程序)

### [2.32 通过机器协议推导并核验性能界](reference/research.md#232-通过机器协议推导并核验性能界)

### [2.33 冻结核心后的无权顶点覆盖](reference/research.md#233-冻结核心后的无权顶点覆盖)

### [2.34 加权覆盖的两条证明路径](reference/research.md#234-加权覆盖的两条证明路径)

### [2.35 公开作业车间基准与跨问题方法迁移](reference/research.md#235-公开作业车间基准与跨问题方法迁移)

### [2.36 OR-Library 容量选址](reference/research.md#236-or-library-容量选址)

### [2.37 分支规则对照与下界合成](reference/research.md#237-分支规则对照与下界合成)

### [2.38 网络证书、原整数模型定理和跨算法合并](reference/research.md#238-网络证书原整数模型定理和跨算法合并)

### [2.39 固定预算选型与费用变化的评价](reference/research.md#239-固定预算选型与费用变化的评价)

### [2.40 固定决策与语义对应](reference/research.md#240-固定决策与语义对应)

### [2.41 按反例增补情景](reference/research.md#241-按反例增补情景)

### [2.42 仿射重构与单向松弛](reference/research.md#242-仿射重构与单向松弛)

### [2.43 程序草稿与路径证明](reference/research.md#243-程序草稿与路径证明)

#### [2.43.1 核验单循环执行路径与步数](reference/research.md#2431-核验单循环执行路径与步数)

### [2.44 从比例保证反推程序和证明](reference/research.md#244-从比例保证反推程序和证明)

### [2.45 中断和恢复比例研究会话](reference/research.md#245-中断和恢复比例研究会话)

### [2.46 比较算法和证明成本](reference/research.md#246-比较算法和证明成本)

### [2.47 比较自动重构与直接求界](reference/research.md#247-比较自动重构与直接求界)

### [2.48 重放生产决策事件](reference/research.md#248-重放生产决策事件)

### [2.49 多种子分级规模实验](reference/research.md#249-多种子分级规模实验)

### [2.50 核对有界整数 MPS 输入](reference/integer.md#250-核对有界整数-mps-输入)

#### [2.50.1 复核 MIPLIB 2017 开发样本](reference/integer.md#2501-复核-miplib-2017-开发样本)

#### [2.50.2 复核整数变量的隐含界](reference/integer.md#2502-复核整数变量的隐含界)

#### [2.50.3 从稀疏整数原文重放定型任务](reference/integer.md#2503-从稀疏整数原文重放定型任务)

### [2.51 在 MPS 模型间传递界并恢复原解](reference/integer.md#251-在-mps-模型间传递界并恢复原解)

### [2.52 按原目标选择整数分支](reference/integer.md#252-按原目标选择整数分支)

### [2.53 增量核验整数分支](reference/integer.md#253-增量核验整数分支)

### [2.54 按权限修复分支证明](reference/integer.md#254-按权限修复分支证明)

### [2.55 比较自主分支搜索](reference/integer.md#255-比较自主分支搜索)

### [2.56 从局部取等条件选择分支](reference/integer.md#256-从局部取等条件选择分支)

### [2.57 核验叶节点与坐标证明](reference/integer.md#257-核验叶节点与坐标证明)

### [2.58 检索研究方法与追踪撤销影响](reference/integer.md#258-检索研究方法与追踪撤销影响)

### [2.59 在切分前核验严格整数界](reference/integer.md#259-在切分前核验严格整数界)

### [2.60 编译修订和重放统一任务](reference/tasks.md#260-编译修订和重放统一任务)

### [2.61 核对共同排程](reference/tasks.md#261-核对共同排程)

#### [2.61.1 核对决策时点](reference/tasks.md#2611-核对决策时点)

#### [2.61.2 按不同时间承诺库存决策](reference/tasks.md#2612-按不同时间承诺库存决策)

#### [2.61.3 核验排程承诺与产能观察](reference/tasks.md#2613-核验排程承诺与产能观察)

### [2.62 检查七类扩展的语义](reference/tasks.md#262-检查七类扩展的语义)

#### [2.62.1 核验实区间多项式](reference/tasks.md#2621-核验实区间多项式)

#### [2.62.2 核验有限历史上的策略](reference/tasks.md#2622-核验有限历史上的策略)

#### [2.62.3 核验有限阶段的递推](reference/tasks.md#2623-核验有限阶段的递推)

#### [2.62.4 核验共享容量分解](reference/tasks.md#2624-核验共享容量分解)

### [2.63 在受限环境中核验实例](reference/tasks.md#263-在受限环境中核验实例)

### [2.64 汇总 M1 核验记录](reference/m1.md#264-汇总-m1-核验记录)

#### [2.64.1 独立核对回归顺序](reference/m1.md#2641-独立核对回归顺序)

#### [2.64.2 独立复核 M1 候选](reference/m1.md#2642-独立复核-m1-候选)

#### [2.64.3 复核修复提交](reference/m1.md#2643-复核修复提交)

#### [2.64.4 复核输入边界与授权](reference/m1.md#2644-复核输入边界与授权)

#### [2.64.5 复核回归审计](reference/m1.md#2645-复核回归审计)

#### [2.64.6 复核规则、信息时点与数据安全](reference/m1.md#2646-复核规则信息时点与数据安全)

#### [2.64.7 提前核验结论范围、变换与执行轨迹](reference/m1.md#2647-提前核验结论范围变换与执行轨迹)

#### [2.64.8 复核 M1 九层和交付阻断项](reference/m1.md#2648-复核-m1-九层和交付阻断项)

#### [2.64.9 复核 P1 建模和需求](reference/m1.md#2649-复核-p1-建模和需求)

#### [2.64.10 复核 P2 程序、搜索和信息访问](reference/m1.md#26410-复核-p2-程序搜索和信息访问)

#### [2.64.11 复核 P3 定理和实现对应](reference/m1.md#26411-复核-p3-定理和实现对应)

#### [2.64.12 复核 P4 算法和变换](reference/m1.md#26412-复核-p4-算法和变换)

#### [2.64.13 复核 P5 的保证推导和候选选择](reference/m1.md#26413-复核-p5-的保证推导和候选选择)

#### [2.64.14 复核 P5 的联合搜索和研究方法复用](reference/m1.md#26414-复核-p5-的联合搜索和研究方法复用)

#### [2.64.15 复核 P6 的 Agent 协议与增量重验](reference/m1.md#26415-复核-p6-的-agent-协议与增量重验)

#### [2.64.16 在新环境重建已绑定回归的台账](reference/m1.md#26416-在新环境重建已绑定回归的台账)

#### [2.64.17 复核冻结候选的事件与扩展](reference/m1.md#26417-复核冻结候选的事件与扩展)

#### [2.64.18 复核条款与试验](reference/m1.md#26418-复核条款与试验)

#### [2.64.19 复核模拟采用与中断恢复](reference/m1.md#26419-复核模拟采用与中断恢复)

#### [2.64.20 复核试验登记与完整报告](reference/m1.md#26420-复核试验登记与完整报告)

#### [2.64.21 复核受限入口](reference/m1.md#26421-复核受限入口)

#### [2.64.22 复核冻结实例的定义域和顺序](reference/m1.md#26422-复核冻结实例的定义域和顺序)

#### [2.64.23 复核冻结版增量成本](reference/m1.md#26423-复核冻结版增量成本)

#### [2.64.24 复核宿主和子进程采样](reference/m1.md#26424-复核宿主和子进程采样)

#### [2.64.25 在 Linux 复核工作进程](reference/m1.md#26425-在-linux-复核工作进程)

#### [2.64.26 复核独立的暂存修复候选](reference/m1.md#26426-复核独立的暂存修复候选)

#### [2.64.27 核对暂存修复候选的交付与回归](reference/m1.md#26427-核对暂存修复候选的交付与回归)

#### [2.64.28 在空闲时检查暂存和恢复副本](reference/m1.md#26428-在空闲时检查暂存和恢复副本)

### [2.65 重放三类算法修改](reference/m2.md#265-重放三类算法修改)

#### [2.65.1 核验调用栈与嵌套循环](reference/m2.md#2651-核验调用栈与嵌套循环)

#### [2.65.2 核验含选择的完整执行树](reference/m2.md#2652-核验含选择的完整执行树)

#### [2.65.3 核验标量程序族的终止与步数](reference/m2.md#2653-核验标量程序族的终止与步数)

#### [2.65.4 核验任意长度向量的单次扫描](reference/m2.md#2654-核验任意长度向量的单次扫描)

#### [2.65.5 核验跨项比较与直接执行](reference/m2.md#2655-核验跨项比较与直接执行)

#### [2.65.6 核对定型栈程序的全输入对应](reference/m2.md#2656-核对定型栈程序的全输入对应)

#### [2.65.7 核对程序族的增量证明](reference/m2.md#2657-核对程序族的增量证明)

#### [2.65.8 对照两种精确算法](reference/m2.md#2658-对照两种精确算法)

#### [2.65.9 核对表格程序的执行成本](reference/m2.md#2659-核对表格程序的执行成本)

#### [2.65.10 核对同版验收索引](reference/m2.md#26510-核对同版验收索引)

#### [2.65.11 逐版重建程序族证明图](reference/m2.md#26511-逐版重建程序族证明图)

#### [2.65.12 在提交证明前生成目标](reference/m2.md#26512-在提交证明前生成目标)

#### [2.65.13 核验近似保证](reference/m2.md#26513-核验近似保证)

#### [2.65.14 核对含选择的程序族](reference/m2.md#26514-核对含选择的程序族)

#### [2.65.15 核对覆盖程序的评分和动作删除](reference/m2.md#26515-核对覆盖程序的评分和动作删除)

#### [2.65.16 对照公共引理和逐版定理](reference/m2.md#26516-对照公共引理和逐版定理)

#### [2.65.17 核对首选动作和后继费用](reference/m2.md#26517-核对首选动作和后继费用)

#### [2.65.18 检查跨循环的标记读取](reference/m2.md#26518-检查跨循环的标记读取)

#### [2.65.19 核对班次衔接的程序族](reference/m2.md#26519-核对班次衔接的程序族)

#### [2.65.20 重放所有选择路径的费用](reference/m2.md#26520-重放所有选择路径的费用)

#### [2.65.21 用同一契约核对不同扫描程序](reference/m2.md#26521-用同一契约核对不同扫描程序)

#### [2.65.22 从程序断言重建循环证明](reference/m2.md#26522-从程序断言重建循环证明)

### [2.66 核对限额搜索](reference/m2.md#266-核对限额搜索)

### [2.67 核对净流量与队列保持定理](reference/m2.md#267-核对净流量与队列保持定理)

### [2.68 核对大域区间证明](reference/m2.md#268-核对大域区间证明)

### [2.69 重放同预算策略对照](reference/m2.md#269-重放同预算策略对照)

## 3. 历史原型

0.1 至 0.4 的 Python 原型、测试、示例、证书和旧文档已统一归入 [legacy](../../legacy/ORProof.md)。使用 Python 3.9 或更高版本，从项目根目录执行以下命令可复核一份局部证书并运行原型测试。

```powershell
Set-Location -LiteralPath .\legacy
python -B orproof.py derive tasks/derive.json --verify results/derived-conditions.json
python -B -m unittest
```

如需运行 Z3 测试，可在 `legacy/` 中使用项目根目录的虚拟环境执行 `..\.venv\Scripts\python.exe -B -m unittest`。更多示例见[0.4 使用指南](../../legacy/docs/quickstart-v04.md)。
