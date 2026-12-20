# P1 多模型登记、费用流证据与知识检索

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P1-08、P1-09 与 I1-01 的首批可执行接口。适用于合成整数分配任务和自然数容量引理。运行命令以项目根目录为工作目录。

## 1. 只补第二班为什么仍会失约

在 [B14 场景](../p5/production-case.md)中，三笔订单共需 6 件。`late` 快照的总容量有 6 件，但首班只有 1 件常规产能，订单 H 却要在首班完成 2 件。精确模型不可行。删去交期约束可以得到费用 10、变动 2 件的方案，恢复时会发现它违反 BR03。

以下命令只依赖 Python 3.9 或更高版本。第一条运行求解与对照，第二条只读取保存的证据并重建模型。重放不会调用费用流求解器或分配枚举器，也不信任保存的状态。

```powershell
python -B -m frontends.production examples/production/task.json --case late > late.json
python -B -m frontends.production examples/production/task.json --case late --replay late.json
```

在报告中查看 `flow.encoded.cut`、`flow.encoded.shortage`、`no_deadline.lower` 和 `no_deadline.recovery.failed_rules`。松弛方案违反原规则时，`no_deadline.original_status` 为 `unknown`。原问题不可行的结论来自精确网络的割证书。若松弛最优解在原问题可行且达到同一个下界，则可以单独闭合这一实例。

### 1.1 其他快照

Table 1-1-1. 合成数据的精确枚举和费用流对照。

| 快照 | 费用 | 变动件数 | 说明 |
| --- | ---: | ---: | --- |
| `base` | 6 | 0 | 保留原计划 |
| `loss1` | 不可行 | — | 总量少 1 件 |
| `repair1` | 8 | 1 | 待批采购测算 |
| `loss2` | 不可行 | — | 总量少 2 件 |
| `late` | 不可行 | — | 仅补第二班，首班仍少 1 件 |
| `repair2` | 14 | 2 | 两班各增 1 件 |
| `reprice` | 18 | 2 | 同一旧方案重新计价为 19 |

[任务清单](../../../examples/production/task.json)记录规则负责人角色、来源、优先级、基准计划、锁定量、单位、时区、有效期、费率和父快照。采购方案必须引用基础快照，保留其常规容量并标成待批。业务确认与数学可行性分列。所有样例均为合成数据，`release` 始终为 `withheld`。

## 2. 三种表示如何对应

[原问题](../../../core/formulations.py)绑定具体实例、快照、次目标与条款来源。[分配编译器](../../../library/allocation/model.py)生成原始分配、整数费用流和删除交期的松弛网络。每个表示均记录编码与解码、目标次序、参数轴、来源规则与编码行之间的双向关系。精确表示不可缺少条款，松弛要显式标注丢弃的规则。登记记录本身不能签发等价证明。

- 分配矩阵按订单和桶的顺序逐行展开。核验器用原始数学项重算每条约束、费用和变动件数。对换 B 和 C 的两件常规产能仍需 6 元，却多改变 2 件。
- 流量下界表示锁定量。桶容量已经包含锁定件。每个允许的订单与桶之间设置两条平行弧，先使用原计划份额，再使用带变动费用的弧。
- 设总需求为 $N$，费用为整数 $C$，变动件数为 $D$。由于 $0\le D\le N$，最小化 $(N+1)C+D$ 保留先费用后变动量的字典序。非规范流量分拆在恢复时重新计算原目标，优先使用基准弧不会增加变动费用。
- 证书绑定快照对应的表示和参数轴。交换 X1、X2 会触发 `E_PARAMETER_MAP`。改变容量、单价、来源或有效时间后旧证书不能直接用于新任务。

[费用流实现](../../../library/flow.py)采用整数供需、有限整数容量和非负弧费用。核验器独立检查流量界、节点守恒与残量网络的约化费用。不可行证书给出节点集合，集合的净供应必须严格大于可流出的上界减去强制流入的下界。`--limit` 只限制直接枚举的候选总数，超限时枚举结果为未知。流证书仍可单独重放。

## 3. 从结构查算法，从结论查证明

[知识条目](../../../library/catalog.json)使用版本化名称和带类型的变量。每条记录保留前提、结论、来源、例子、反例和依赖。[索引](../../../core/knowledge.py)按谓词与参数类型匹配，跨实例或不同方向的前提无法合并。检索不执行条目里的字符串。

```powershell
python -B -m frontends.knowledge --task examples/production/task.json --case repair2 --verify
python -B -m frontends.knowledge --task examples/production/task.json --case repair2 --group H --verify
python -B -m frontends.knowledge --task examples/production/task.json --case repair2 --group H B C --verify
python -B -m frontends.knowledge --capacity examples/warehouse.json --group West --verify
```

第一条根据网络结构查找费用流算法并重放证书。其余三条根据所求下界检索引理，依次得到 1、2、3 件的最低额外需求。核验下界需要 [Lean 工具链](../../../formal/README.md)。移除 `--verify` 可以只查看匹配。加入 `--withdraw reserve_floor@1` 可以检查撤销对方法和引理的影响。

Table 3-1-1. 检索结果和可用范围。

| 状态 | 含义 |
| --- | --- |
| `missing_premises` | 返回未绑定变量和缺失前提 |
| `suggestion_only` | 猜想、经验或依赖被阻塞的候选 |
| `proposal_only` | 研究方法只提出辅助不等式和子目标 |
| `requires_replay` | 已匹配声明，等待独立核验 |
| `withdrawn` | 指定版本已撤销 |

[容量方法](../../../library/capacity.py)从全部允许路线重建订单子集的可服务资源，禁止只计入历史使用过的桶。[Lean 核验](../../../formal/capacity.py)为每条允许边引入自然数变量，从完整交付和常规容量上限推出额外用量下界。结论以完整交付为前提，不承诺该任务一定有解。表数据到数学项的编码仍依赖信任。费用流证书检查器、模型变换和程序实现尚无任意规模的 Lean 细化证明。

需要追踪多次修订时，参见[定理实例与依赖失效](../p3/proof-instances.md)。其中的仓储例子为同一结论保留两份独立证明，撤销容量引理后仍可核对另一份证据。

## 4. 回归

```powershell
python -B -m unittest tests.test_flow tests.test_production tests.test_knowledge
python -B -m tests.differential.production
```

[独立对照](../../../tests/differential/production.py)枚举 576 组容量、价格和交期开关组合，逐项比较最优目标对或不可行结论。通过这些有限测试不能推断任意模型等价，也不能替代业务授权。
