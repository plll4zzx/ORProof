# 研究实验与基础设施对照

> 写作日期：2026-12-25
>
> 范围：从仓库根目录运行，按相应版本核对环境和输入。返回[原索引](../agent.md)。

### 17.10 用同一份原契约比较扫描和情景分离

第 17.9 节的五个公开输入各有一个情景。直接运行分离循环时，首次加入情景即加载全部约束。为了观察多次选择，再将同一模型逐行分组，保持变量、方向、费用和比率不变。只适用于全部情景共用同一决策的合取语义。下列对照不适用于期望目标或观测后可改变的动作。

在仓库根目录运行。每次建立新目录，不需要手写题目专用 Lean。最后一步对原始未拆分模型重新生成并核验命题。即使新分组上的证明通过，也须检查原模型的结果。

```bash
python -B - <<'PY'
from pathlib import Path
from tempfile import mkdtemp
from formal import kernel
from tests.p7 import m4_challenge as study, m4_transfer as public
from tests.p7.m4_symbolic import parse, encode, render

out = Path(mkdtemp(dir=".tools", prefix="public-cross-"))
print(out, study.build())
for key in public.CASES:
    model, ratio = parse((public.PUBLIC / (key+".json")).read_bytes())
    assert ratio == 1
    rules = [r for s in model["scenarios"] for r in s["rows"]]
    split = dict(model, scenarios=[dict(name=f"s{i}", rows=[r]) for i,r in enumerate(rules)])
    candidate, factor = parse(encode(dict(model=split, ratio=1)))
    for label, task in (("original", model), ("split", candidate)):
        result = study.trial(task, factor, "refine", out/f"{key}-{label}")
        study.save(out/f"{key}-{label}-report.json", result)
        print(key, label, result["status"], [s.get("cost") for s in result["history"]])
        if result["status"] != "accepted":
            continue
        source, names = render(model, ratio, result["history"][-1:])
        status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
        (out/f"{key}-{label}-host.lean").write_text(source, encoding="utf8")
        (out/f"{key}-{label}-host.log").write_text(log, encoding="utf8")
        print(key, label, "host", status)
PY
```

核对每次加入的情景和 `cut`、`progress` 声明。中间点的费用可能更低，但若违反尚未加入的约束，就不能作为原问题可行上界。最后重验只覆盖该点与原保证，未证明任意数据转换或整个提议过程的实现对应。

### 17.11 用同一入口运行新的 ORProof 策略

第 17.9 节的独立选题流程保持原状。以下为开发实验，复核源码为 `9465958`。先在仓库根目录激活项目环境，确认 `lean` 和 `lake` 指向 4.19.0。在同一个终端运行下列命令。

#### 17.11.1 单项执行

输入采用[公开模型](../../../examples/p7/m4/B05.json)的格式。支持完整覆盖、共同决策、整数线性最小化和不小于 1 的比率。输入上限为 64 KiB、64 变量和 4096 个系数。文中的本地摘要用于复现，正式评估须在接触输入前登记摘要和接触史。

```bash
work=$(mktemp -d .tools/m4-control.XXXXXXXX)
task=examples/p7/m4/B05.json
digest=$(python -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$task")
python -B -m tests.p7.m4_close --output "$work/one" --input "$task" --digest "$digest" --program examples/p7/control/band.orp
```

输出目录须不存在。用 `--prior 上轮报告文件 上轮打印的摘要` 传入本入口的接触史，可重复指定。若提供历史报告，已接触的结构会被拒绝。六维及以下保持旧键。更高维度先归一化不等式方向和公因子，再按变量边界与系数排序。逐行排序丢失了跨行列对应，可能误拒不同模型。缺省不载入外部历史，单题成功不能认定为未见题。

[控制器](../../../tests/p7/m4_control.py)调用现有 `program v1` 编译、执行和重放接口。可编辑[扫描](../../../examples/p7/control/scan.orp)、[按违反行数分离](../../../examples/p7/control/separate.orp)或[三次扫描选择情景](../../../examples/p7/control/band.orp)。输入 `hits` 为违反行数，`gaps` 为违反量绝对值之和，`costs` 为原目标费用。索引从零开始。

- `loaded = 0` 时，每项代表一个情景。返回 0 提交当前点，返回 1 请求加载至多 64 个候选点，返回 `i + 2` 将第 i 个情景加入松弛问题。
- `loaded = 1` 时，每项代表一个候选点。返回 `i + 2` 提交第 i 个点。大盒会在展开前拒绝扫描。
- 分离时由宿主按目标方向取初始端点，执行松弛求解并反馈，至多每个情景加入一次。提交后必须在全部原始约束上证明保证。

查看 `run/execution.json` 中的决策、观测和控制流。查看 `run/report.json` 的 `attempts` 和同名 Lean 文件。小模型先用 `omega`，仅在明确的算术未证时切换到 `grind`。高维模型通过原始行的价格组合证明下界，尝试证明比率 1。线性松弛有间隙时可能无法闭合。出口码 2 表示未获证或拒绝输入。

[证明生成器](../../../tests/p7/m4_codegen.py)只支持顺序循环、标量局部状态、条件分支、并行赋值、只读向量索引和有限算术运算。Lean 按本次执行的步数上限归约生成的控制流，检查索引域、循环不变量、秩和返回值，并从原模型重算反馈。分离还检查切割和缺失情景数递减。通用控制流义务、宿主求解实现和翻译正确性仍需单独证明。

#### 17.11.2 复现候选搜索和三档对照

```bash
python -B -m tests.p7.m4_close --output "$work/replay" --seed 373d6de150887f788616cd97e12660bb
```

省略种子时，入口写完 `plan.json` 后生成新开发样本。用 `inputs.json` 核对输入顺序和摘要。用 `report.json` 查看全部结果和接触记录。生成的程序保存在每个算例的策略目录内。搜索先在 12 道训练题上比较八个程序的修订次数，再对基线、单循环和双循环入选程序分别核验。训练得分不能直接授权返回候选解。

下列补充对照使用一个共享变量和三个需求组。对同一输入分别执行三种策略，比较 `moves`、`cost` 和原问题保证。

```bash
python -B - "$work" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
from tests.p7.m4_close import dense, save, single

out = Path(sys.argv[1])
model = dense(64)
model["objective"] = [10] + list(range(1, 64))
model["scenarios"] = []
for i, demands in enumerate(((7, 6, 5), (13, 12), (28,))):
    a = [1] + [int(j % 3 == i) for j in range(63)]
    rows = [dict(rule=f"d{k}", coefficients=a, sense="ge", rhs=b) for k, b in enumerate(demands)]
    model["scenarios"].append(dict(name=f"s{i}", rows=rows))
path = out/"shared.json"
save(path, dict(model=model, ratio=1))
digest = sha256(path.read_bytes()).hexdigest()
programs = [Path("examples/p7/control/separate.orp"), out/"replay/B07/gap/policy.orp",
            Path("examples/p7/control/band.orp")]
for i, source in enumerate(programs):
    single(out/f"shared{i}", path, digest, source)
PY
```

### 17.12 重放 M4.11 的求解请求与反馈

使用项目 Python 环境和 Lean 4.19.0。在仓库根目录执行。下列摘要来自公开文件，供开发重放。独立评估需要另行登记实际接触史。

```bash
work=$(mktemp -d .tools/m411.XXXXXXXX)
task=examples/p7/m4/B05.json
digest=$(python -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$task")
python -B -m tests.p7.m411 --input "$task" --digest "$digest" --output "$work/one"
```

[主程序](../../../examples/p7/control/session.orp)与第 17.11 节的单轮策略使用不同的输入约定。程序初次收到空向量，返回 1 请求初始端点。之后每轮增加一个长度为 `loaded` 的反馈块，块内顺序与原情景一致。`n` 为已收到的向量总长，`hits`、`gaps` 和 `costs` 分别保存违反行数、违反量之和和原始费用。返回 `i + 2` 要求把情景 i 加入当前松弛并求解，返回 0 提交当前点。

[请求接口](../../../tests/p7/m411.py)每次都用已收到的前缀从头运行程序。该设计允许在冻结运行时上重建状态，代价是重复执行前缀。不能用最后一次的步骤数代表总成本。每个请求均受本轮剩余时间和请求总数限制。初始点与求解目标取决于登记的保证。只求可行时使用常数目标，原始费用仍由原问题计算。比率任务必须重验原保证，求解失败不能自动改用可行性结论。

查看 `binding.json` 和 `report.json` 核对输入、版本、程序和证明尝试。查看 `execution.json` 中每个前缀的请求和反馈。Lean 文件中的 `transition` 核对控制流返回值，`prefixGoal` 从原模型重算反馈和已加入情景的可行性，并比较抽象策略选出的动作。终点的比率或可行性单独核验。

#### 17.12.1 生成新分支并重验

```bash
python -B -m tests.p7.m411_study --output "$work/study"
arm="$work/study/new0-candidate"
python -B -m tests.p7.m411 --input "$task" --digest "$digest" --program "$arm/algorithm.orp" --reference "$arm/report.json" --output "$work/edited"
```

可通过 `--seed` 重放 `draw.json` 中的种子。要复测登记的真实输入，在研究命令后加上 `--batch "$ORPROOF_MIPLIB_2017" --pilot "$ORPROOF_P0033"`，分别指向原登记目录和压缩文件。只使用本机已经具备的原始文件。程序按注册清单逐项核对来源，当前入口遇到未覆盖样本时保留报告并返回 2。

[结构搜索](../../../tests/p7/m411_search.py)先在训练任务上尝试基本评分，再利用观察到的违反行数和违反量阈值生成嵌套分支。比较条件包括未完成数量、修订次数和树的大小。为检查迁移，另取训练动作与基线不同的最优分支程序。该组未必胜过基线。训练缓存只复用同题同序的松弛提议，测试重新求解。

`--reference` 只读上次回执中的评分树。重验会重新构造和证明引理，未指定时使用最大违反量。选择条件变化可能使原引理或参考动作失效。[程序族证明](../../../library/p7/Feedback.lean)要求每个非空可采纳子问题的求解器满足其契约。它证明抽象策略的进度和终止，最优性、实际求解器的全输入正确性、宿主到 Lean 的完整编译对应需要其他证据。

### 17.13 重放 M4.12 的原生执行和整数界

在 POSIX 环境中准备支持溢出检查内建函数的 `/usr/bin/cc`、Lean 和项目 Python 环境。以下命令复用开发种子，每次写入新目录。两个环境变量分别指向已登记的 MIPLIB 2017 目录和 p0033 压缩文件。只运行算法实验时一并去掉两个数据参数。

```sh
work=$(mktemp -d .tools/m412.XXXXXXXX)
python -B -m tests.p7.m412 --output "$work/run" \
  --seed e168c903fde125bb51e03ba424b6426b \
  --batch "$ORPROOF_MIPLIB_2017" --pilot "$ORPROOF_P0033"
```

[实验入口](../../../tests/p7/m412.py)先搜索再抽题。省略 `--seed` 会重新抽取开发题。核对 `version.json`、`search.json` 和 `draw.json` 中的冻结清单、候选、训练输入及抽题摘要。新抽题和种子重放都不能补作 M4.7 或 M4.8 的独立验收。

[原生执行器](../../../tests/p7/m412_native.py)只处理单循环、标量状态和当前帧读取，使用有符号 64 位算术，反馈宽度为 1 到 64。查看各组的 `algorithm.orp`、`program.c`、`native.json` 与 `replay.json`。在线执行保留程序位置，将求解请求交给宿主。离线解释器从头重放各前缀，随后用 Lean 核验。控制耗时在相同反馈上交替测量七次，解释器包含出口检查。不要将两条路径的耗时差当作端到端加速。

[结构搜索](../../../tests/p7/m412_search.py)在最多五个叶子的加乘表达式中按初始反馈去重。训练缓存只用于同题、同活动集和同一请求。优先减少失败、修订和运算次数，再取动作不同于基线的候选。查看 `report.json` 下的 `attempts` 和对应日志，检查失败及重试记录。

[整数界实验](../../../tests/p7/m412_bounds.py)在各题目录保存证书和 Lean 审计日志。原模型上下界需除以 `scale`。`incidence_projection_only` 仅适用于投影，`unresolved` 保留排除原因。真实组只要有一题缺原模型证明，命令即返回 2。未提供真实数据的运行不计入该组。

### 17.14 重放 M4.13 的结构搜索和消融实验

沿用 17.13 的工具链和数据路径。在仓库根目录运行以下命令。省略两个数据参数可只跑算法实验，省略种子可重新抽取开发题。保留完整的输出目录，避免不同候选混用回执。

```sh
work=$(mktemp -d .tools/m413.XXXXXXXX)
python -B -m tests.p7.m413_study --output "$work/run" \
  --seed 81c54ac0a0ea4db2bf69d963287f111f \
  --batch "$ORPROOF_MIPLIB_2017" --pilot "$ORPROOF_P0033"
```

1. 在 `search.json` 中查看 [结构搜索](../../../tests/p7/m413.py) 的训练结果和选定程序。先比较失败数，再比较求解请求数与累计输入行数之和，最后比较控制步数。该权重是实验选择，无法换算成实际求解时间。初始盒点和停止动作不计为求解请求。重复进入后续子问题的行按实际提交次数累计。
2. 在 `arms` 下查看 [命题发现](../../../tests/p7/m413_infer.py) 的 `rejected` 和 `clauses`。反例为归纳步骤中的状态，可以是不可达状态。只有 Lean 检查过的命题才有证明效力。每个程序的 `foldAction` 将抽象归纳和实例动作联系起来。
3. 在 `draw.json` 中核对训练设计与各题的摘要。四个 `sample` 题各运行四组。`base` 为原结构，`loop` 改循环及位置编码，`partition` 只重组情景，`joint` 同时应用两项。三道 `wide` 题只运行原结构与联合方案。各组的 `grouped.json` 保留求解任务，`sourceRatio` 回到分组前的任务。
4. 在 `native.json` 和 `replay.json` 中核对各次请求。原生执行器单独保存各循环的度量。对形如 n 减游标的度量，下一帧到达时先补入新增的宽度，再检验是否严格下降。该实现支持当前帧的标量控制，不能读取任意历史帧。
5. 对真实组查看 `path.json`、`prices.json` 或 `tree.json` 及对应证书。整数点由[求解端](../../../tests/p7/m413_integer.py)提出。对照 `improvedAllowed` 和 `improvedCost` 核对原模型可行性与费用。原模型证据不齐时进程返回 2，具体范围按各题的 `scope` 和 `status` 判断。

运行 `python -B -m unittest tests.test_p7_m413` 可单独复测嵌套循环、跨帧度量、缺失不变量、删行及错误费用。

### 17.15 把训练选出的结构迁移到登记的 MPS 对照题

先按 17.14 运行搜索。从该次 `draw.json` 取得 `design`，按此摘要绑定训练记录。下面命令沿用同一个 `work`。重跑搜索时计时可能变化，不能直接套用另一次搜索的摘要。

```sh
digest=$(python -B -c 'import json,sys; print(json.load(open(sys.argv[1]))["design"])' "$work/run/draw.json")
python -B -m tests.p7.m413_mps --design "$work/run/search.json" \
  --digest "$digest" --pilot "$ORPROOF_P0033" --output "$work/transfer"
```

[迁移入口](../../../tests/p7/m413_mps.py)只读取两组策略参数。新运行重新构造程序、推导不变量、求解并生成 Lean 证据。原始 MPS 可行性及费用由 `RawTask.feasibleCost` 证明。另查 `transferred`，它要求原题与重组模型在所有点的约束判定和费用一致。即使同一决策在新旧模型都可行，改变约束仍可能破坏该证明。开发对照不提供最优性保证，不同运行的中间解和调用次数也可能不同。

### 17.16 复测 M4.14 的适用条件和误选代价

沿用 17.13 的编译环境。主实验使用 12 道历史训练题和 30 道生成题。先保存训练设计，再抽取开发输入并写入全部选择。以下命令使用历史种子复现比较。省略种子会重新抽题，省略两个数据参数可只运行开发题。

```sh
work=$(mktemp -d .tools/m414.XXXXXXXX)
python -B -m tests.p7.m414_study --output "$work/run" \
  --seed 9643e600611a11540c0ee56191cb5430 \
  --batch "$ORPROOF_MIPLIB_2017" --pilot "$ORPROOF_P0033"
```

包含真实组时，缺少原模型上下界的题会使命令返回 2。先检查 `report.json` 中的 `comparison.results` 和 `miplib.results`。失败、费用不同或超时的比较不能解释为收益。每次训练重算策略和证据，求解器的中间点、返回状态、运行时间和报告摘要可能变化。

1. 在 `design.json` 中检查 `plans`、训练记录 `records`、条件树 `policy` 和固定策略 `static`。分组后的累计行数加求解请求数是工作量指标。训练时优先减少失败，再最小化该指标，平局时比较控制步数。
2. 在 `predictions.json` 中检查输入摘要、分支路径和训练支持题数。`abandon` 保留原题分组，`adopt` 采用 M4.13 单行策略，`modify` 开头的策略重新生成分支并调整分组。每题对照去除重复策略。`regret` 表示选中方案比本题已比较方案中的最低工作量多出的数值。
3. 在各题目录核对 `algorithm.orp` 和 Lean 日志。分段评分方案的 `scoreCeiling`、`absorbing`、`jumpSound`、`skipExactly` 分别检查评分上界、任意后缀保持、触顶跳转和停止阈值的充要条件。
4. 对混合整数题查看 `witness.json` 中的候选轨迹和终止原因。分子向量用 `den` 还原，原始费用为 `cost / den`。证书报告中的上下界统一除以 `scale`。求解器返回 `cutoff_unknown` 只说明后续改进未决，已获证的区间单独保留。

使用上一步训练记录运行[全候选诊断](../../../tests/p7/m414_diagnosis.py)。下列命令从该次预测文件读取设计摘要。单独复核历史设计时，须与台账记录的设计摘要比对。

```sh
digest=$(python -B -c 'import json,sys; print(json.load(open(sys.argv[1]))["design"])' "$work/run/predictions.json")
python -B -m tests.p7.m414_diagnosis --design "$work/run/design.json" \
  --digest "$digest" --output "$work/diagnosis"
```

诊断任务先固定选择，再执行全部候选。查看 `trials.json` 和报告中的 `failures`、`regrets`、`worst`。只有代价差最大的一对方案在 `chosen` 和 `best` 目录重新求解并交给 Lean。其余观测用于分析决策质量，不能充当数学验收。单独运行 `python -B -m unittest tests.test_p7_m414` 可检查分支、错误命题、变量类型和误选统计。

### 17.17 用已知算法和证明检查基础设施

准备 Lean 和本机 C 编译器。在仓库根目录运行以下命令，每次使用新的输出目录。

```bash
mkdir -p .tools
work=$(mktemp -d .tools/m415.XXXXXXXX)
python -B -m tests.p7.m415_audit --output "$work/full"
python -B -m unittest tests.test_p7_m415
```

先读 `report.json`。核对 `inventory`、两份 `controls` 的任务和程序身份、`family` 与 `without_library`。对照 `*-goals.json` 与 `*-proof.json` 区分义务和证明。再看 `census.json` 的 `library_imports`、`paths` 和 `programs`。静态导入路径需要结合调用条件复查。

单独检查反馈程序时，换入自己的两份输入。程序遵循 [compile_policy](../../../tests/p7/m4_control.py) 的宿主契约。每帧给出等宽的 hits、gaps 和 costs，moves 从空前缀开始，每增加一帧给出一个预期动作。动作 0 结束会话。

```bash
python -B -m tests.p7.m415_audit --output "$work/trace" \
  --source examples/p7/audit/memory.orp --fixture examples/p7/audit/memory.json
```

若返回 2，先看 `trace.issue` 或未通过的对照。对照 `sites.json` 找出源行和义务，`calls.json` 只含已经与预期相符的前缀。修订后在新目录重跑。只有解释器重放和预期一致后才比较原生路径。Lean 对 `execution.lean` 的结论限于给定前缀的返回值。退出码 0 也保留 `agent=not_run` 和 `acceptance=open`。

### 17.18 复测过程调用和解恢复

先按上一节准备环境。下面的 [ORProof 程序](../../../examples/p7/audit/procedure.orp)用带契约的过程返回动作。第 15 行的短路条件使越界读取不可达。把等号改成小于号后，首个非空前缀应在同一行报告 `E_INDEX`。

```bash
mkdir -p .tools
work=$(mktemp -d .tools/m415.XXXXXXXX)
python -B -m tests.p7.m415_audit --output "$work/calls" \
  --source examples/p7/audit/procedure.orp --fixture examples/p7/audit/memory.json
python -B -m unittest tests.test_p7_m415 tests.test_p7_m415_package
```

**提交数学定义和证明。** 使用本机审阅过的 Lean 源码。入口沿用 `formal.vector` 的本地库信任假设。Lean 构建可执行代码，摘要只绑定内容，不提供隔离。不要把未经审阅的外部源码直接交给该入口。

1. 任务方给出 [原题](../../../examples/p7/audit/residual.json)和[目标谓词](../../../library/p7/ResidualGoal.lean) `requirement : ORProof.Semantics.Task → Prop`。
2. 提交者按依赖顺序提供[定义及辅助引理](../../../library/p7/Residual.lean)和[任务证明](../../../library/p7/ResidualLemma.lean)。独立引理的出口为 `theorem extensionProof : requirement target`。入口从原题生成 `target`。
3. 需要原题最优解时，提供[恢复构造](../../../library/p7/ResidualProof.lean) `solution : Solution (normalized target)`，同时指定待核对的原题解和目标值。可省略独立引理及其接口，参见[最大化实例](../../../library/p7/ComplementProof.lean)。
4. 先生成 `scope.json` 和 `Replay.lean`，核对原题、目标、依赖次序、源码及生成的声明，再用同一摘要复核。每次输出到新目录。

```bash
set -- --task examples/p7/audit/residual.json \
  --interface library/p7/ResidualGoal.lean \
  --library library/p7/Residual.lean library/p7/ResidualProof.lean library/p7/ResidualLemma.lean \
  --point 3 6 --cost 12
pin=$(python -B -m experiments.reviewed_package "$@" --output "$work/review")
cat "$work/review/scope.json" "$work/review/Replay.lean"
```

审阅完毕后，在同一终端执行以下命令。

```bash
python -B -m experiments.reviewed_package "$@" --pin "$pin" --output "$work/result"
cat "$work/result/report.json"
```

只验证引理时，去掉 `ResidualProof.lean`、`--point 3 6` 和 `--cost 12`，重新生成摘要。在报告中核对 `scope.declarations` 和 `axioms`。只有 `extensionProof` 和对应宿主声明时，不产生最优性结论。证明失败时，用 `lean.log` 中的行号查询 `source_lines` 对应的库文件和源行。更改任务、依赖或提交内容后，重新审阅并核验。

### 17.19 核验扩展程序及展开前后的对应关系

在仓库根目录使用已配置的 Python、Lean 和本机 C 编译器。执行[扩展语法](../../language/algorithms.md#6-在程序中声明引理求解子问题和恢复原解)的两个实例时，无需为每个实例另写 Lean 文件或 Python 适配器。

```bash
mkdir -p .tools
work=$(mktemp -d .tools/m415.XXXXXXXX)
d=examples/p7/audit
python -B -m tests.p7.m415_bridge --program "$d/dynamic.orp" --task "$d/residual.json" --output "$work/dynamic"
python -B -m tests.p7.m415_bridge --program "$d/shift.orp" --task "$d/complement.json" --output "$work/shift"
python -B -m tests.p7.m415_bridge --program "$d/dynamic.orp" --lemmas-only --output "$work/math"
python -B -m tests.p7.m415_audit --source "$d/recursive.orp" --fixture "$d/memory.json" --output "$work/feedback"
python -B -m unittest tests.test_p7_m415_bridge
```

先看 `report.json`，再查看展开为 v1 的 `program.json`、两份执行记录 `before.json` 和 `after.json`、证明文件 `Replay.lean` 与 `lean.log`。

- `instance_checked` 表示原题与对应义务均通过。使用 `solve` 时另核对 `children`。解释器的有限枚举上限设为 1，若其退出报告为 `unknown`，仍然保留原始记录。原题最优性须由 Lean 的 `original` 闭合。
- `lemmas_checked` 只说明该文件中声明的引理通过。该模式解析程序，不执行算法或核验原题。
- `trace_checked` 只覆盖反馈输入的给定前缀。这里的原生会话与上面的栈机证明分别记录。

在第一条核验命令中加上 `--depth 2` 并换用新目录，预期返回 2。查看 `issue.diagnostic` 中的 `E_BUDGET` 及递归调用位置。若出现 `E_RANK`，检查递减量和更新式。若子问题出现 `E_PRE`，先核对区间下界是否大于上界。修订后在新目录重新核验。
