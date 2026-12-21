## Markdown 文档生成规范

插件最适合结构稳定的 Markdown 文档。目标是让 Markdown 源文件本身可读，同时能可靠转换成舒适的 HTML 阅读页。

### 基本原则

- Markdown 是主源。
- 使用 UTF-8。
- 尽量使用标准 Markdown 语法。
- 避免不必要的原生 HTML。
- 图片和资源放在 Markdown 同级目录或附近的子目录中。
- 粘贴图片默认保存到 `images/`。
- 使用相对路径，不使用绝对本地路径。
- 不把图片保存成 base64。

推荐目录结构：

```text
project/
  docs/
    survey.md
    images/
      trace-graph.png
      pasted-20260607-153012-123.png
```

### 推荐文档结构

```markdown
# 标题

> 写作日期：YYYY-MM-DD
> 范围：本文覆盖的数据源、论文、代码库或系统。

## 1. 背景与问题
## 2. 核心概念
## 3. 方法或系统分类
## 4. 对比表
## 5. 工程启发
## 6. 空白与后续问题
## 参考文献

[R1] 作者. *标题*. 来源, 年份. URL
```

长文档中，每个主要小节通常应该回答：

- 这个小节回答什么问题？
- 覆盖了哪些来源或相关工作？
- 使用了什么方法、证据或对比？
- 有哪些局限？
- 它和本文主题有什么关系？

### 标题与锚点

使用标准 Markdown 标题：

```markdown
# 文档标题
## 1. 一级小节
### 1.1 二级小节
```

规则：

- 不要跳过标题层级。
- 标题要可读，不要只有编号。
- 长文档建议使用编号标题。
- 需要稳定链接的小节可以显式写锚点：

```markdown
## 2.2 OpenTelemetry：重要底座 {#opentelemetry-foundation}
```

内部链接示例：

```markdown
参见 [OpenTelemetry 小节](#opentelemetry-foundation)。
```

### 引用与参考文献

正文中使用 `[R数字]` 引用：

```markdown
HarnessAudit 指出，只看最终输出会漏掉轨迹中的越权行为 [R9]。
多个引用可以连续写 [R10][R14][R46]。
```

参考文献放在 `## 参考文献` 小节下：

```markdown
[R9] Chengzhi Liu et al. *Auditing Agent Harness Safety*. arXiv:2605.14271, 2026. https://arxiv.org/abs/2605.14271
```

推荐字段顺序：

```text
[R编号] 作者. *标题*. 出版源或说明, 年份. URL
```

规则：

- 每个引用编号唯一。
- 正文中的每个引用都要能找到对应参考文献条目。
- 文献标题用 `*标题*` 包裹。
- 作者放在标题前面。
- 如果没有作者，可以直接从标题开始，但不要编造作者。
- URL 放在条目末尾。

可接受的无作者格式：

```markdown
[R16] *Agent Trace: Open Specification for Tracking AI-Generated Code*. Version 0.1.0 RFC, 2026. https://agent-trace.dev/
```

显式作者字段格式：

```markdown
[R1] Authors: Adam AlSayyad, Kelvin Yuxiang Huang, Richik Pal. *AgentTrace: A Structured Logging Framework for Agent System Observability*. arXiv:2602.10133, 2026. https://arxiv.org/abs/2602.10133
```

### 公式

行内公式：

```markdown
其中 $S$ 是 trace surface，$E$ 是事件内容。
```

块级公式：

```markdown
$$
L(S,E,C)\to R
$$
```

规则：

- 块级公式前后留空行。
- 不要在公式里混入 Markdown 链接。
- 变量首次出现时在正文中解释。

### 图片

使用标准 Markdown 图片语法。为了避免打包工具把 README 示例误判成真实坏链，下面示例故意加了空格：

```markdown
! [Trace graph overview] (images/trace_graph.png)
```

真实写作时，删除 `!` 后面和 `(` 前面的空格。

每张图都要有编号和图题。编号按章节排序，格式为 `Fig. 章节号-小节号-图序号`。例如 `Fig. 2-1-1` 表示 `2.1` 小节中的第 1 张图。图题建议放在图片下一行：

```markdown
![Trace pipeline overview](images/trace-pipeline.png)

Fig. 2-1-1. Trace pipeline overview.
```

规则：

- 图片路径使用相对路径。
- 图片放在 `images/` 或合适的资源目录中。
- `alt` 文本写成可读说明。
- 图片编号按所在章节连续递增。
- 不使用 base64 图片数据。
- 文件名尽量使用小写英文、数字、短横线和下划线。

推荐命名：

```text
images/memory-lineage-graph.png
images/agent-trace-pipeline.png
images/pasted-20260607-153012-123.png
```

避免：

```text
images/screenshot 1 (final).png
C:\Users\name\Desktop\figure.png
data:image/png;base64,...
```

### Mermaid

使用 fenced Mermaid 代码块：

````markdown
```mermaid
flowchart LR
    A["Input"] --> B["Trace"]
    B --> C["Audit"]
```
````

Mermaid 图也按图片规则编号，并在代码块后添加图题：

````markdown
```mermaid
flowchart LR
    A["Input"] --> B["Trace"]
```

Fig. 3-2-1. Trace dependency flow.
````

规则：

- Mermaid 代码块前后留空行。
- 节点文本尽量短。
- 中文节点建议放在引号里。
- Mermaid 图题和编号写在代码块后。
- 长解释放在图前或图后，不塞进图里。
- Mermaid 用于结构、流程、依赖、分类。

### 表格、列表与代码

使用标准 Markdown 表格：

```markdown
Table 4-1-1. Related work comparison.

| 工作 | 关注点 | 启发 |
| --- | --- | --- |
| MemLineage [R10] | memory lineage | 需要保留派生链 |
```

每个表格都要有编号和表题。编号按章节排序，格式为 `Table 章节号-小节号-表序号`。例如 `Table 4-2-1` 表示 `4.2` 小节中的第 1 个表格。表题建议放在表格上方。

代码块注明语言：

````markdown
```json
{"trace_id": "abc", "event": "memory_write"}
```
````

规则：

- 表格单元格尽量短。
- 表格编号按所在章节连续递增。
- 不使用跨多行表格单元格。
- 长解释放在表格外。
- 避免深层嵌套列表。
- 代码块只放代码、配置或结构化示例。

### 写作风格

- 先说明问题，再介绍方法。
- 先给结论，再给证据。
- 概念首次出现时解释清楚。
- 不要把引用堆在段尾而不说明引用支持什么。
- 长段落拆短，方便 HTML 阅读。

### 生成后检查清单

- 标题层级连续。
- 目录结构清楚。
- 显式锚点唯一。
- 图片路径是相对路径。
- 图片文件存在。
- 图和表格都有按章节排序的编号与标题。
- Mermaid 代码块闭合。
- 公式分隔符闭合。
- 表格分隔行正确。
- 正文引用都有参考文献条目。
- 参考文献标题用 `*标题*` 包裹。
- 参考文献作者、标题、来源、年份、URL 清楚。
- 没有不必要的原生 HTML 或 base64 图片。
