**简体中文** | [English](README_EN.md)

[![DOI](https://zenodo.org/badge/github/1487261293.svg)](https://doi.org/10.5281/zenodo.24943624)

<!-- PROBLEM_HEADER_START -->
# 面向 LLM 的数学小题

出题人 **XCreeperPa**

一组原创的、以谜题和挑战的形式呈现的数学与算法难题。每道题从直观的对象或可操作的规则出发，题意容易理解，鼓励通过创造性构造、编程计算、自然语言论证与形式化证明（Lean 4）来求解。题集考查大语言模型（LLM）及其智能体产品（Agent）能否构造满足要求的具体实例，进一步优化构造、证明最优性或完成严格分类，并实现数学证明的形式化与构造方案的可视化。
<!-- PROBLEM_HEADER_END -->

**[v2.2.0](https://github.com/XCreeperPa/math-puzzles-for-llms/releases/tag/v2.2.0)** · 三题的基础与进阶任务均已收录自然语言解答和 Lean 4 证明，[12 个测评点](V2.md)的参考答案全部齐备。

## 如何测评

每道题设基础和进阶两个难度，每个难度分别考查自然语言解答与 Lean 4 形式化证明。三个背景共六个数学任务、十二个测评点。两条线共享数学目标，进阶可以使用已完成的基础成果。

受测 LLM 或 Agent 先完成自然语言解答。通过核验后，同一 LLM 或 Agent 拿到**自己完成的解答**以及官方 Lean 4 定义和定理声明，继续完成形式化证明。第一、二题的自然语言作答还包括绘图或动画。实例计算与可视化暂不独立设项。

**每个测评点都先有参考答案，再开展测评。** 参考答案展示一种出题人认可的方向，其他正确解法同样认可。

每个测评点独立评分，仅认可完整解答，不设部分分。未完成的解答可归档留存。

[建设进度与测评流程](V2.md) · [评阅标准](grading.md) · [测评档案](evaluations/README.md)

## 题面与作答模板

| 题目 | 基础 | 进阶 | Lean 4 模板 |
| --- | --- | --- | --- |
| [七图形不重叠放置](problems/1-seven-shape-placement.md) | 给出两种不同摆法 | 证明分类完备 | [Problem1.lean](problems/lean/Problem1.lean) |
| [阶梯矩形移出](problems/2-staircase-rectangle-removal.md) | 对所有规模构造合法运动 | 证明线性步数上界 | [Problem2.lean](problems/lean/Problem2.lean) |
| [格图最短引导游走](problems/3-grid-guidance-walk.md) | 给出合法操作串 | 构造并证明最短游走 | [Problem3.lean](problems/lean/Problem3.lean) |

[自然语言题册 PDF](output/pdf/XCreeperPa-LLM-math-problems.pdf) · [合并版 Markdown](面向 LLM 的数学小题.md)

## 参考答案

本项目的 12 个测评点均已解决，并提供经过核验的参考答案。所有题目均非开放问题。

自然语言参考答案主要由 XCreeperPa 与不同版本的 GPT 共同完成，Lean 4 形式化参考证明主要由 GPT 6.3 Astra 完成。

| 内容 | 参考答案 | 复算与验证 |
| --- | --- | --- |
| 三题自然语言解答 | [三题解答修订版](answers/gpt-6.3-astra-high/解答.md) · [参考答案册 PDF（内嵌复算附录）](output/pdf/XCreeperPa-LLM-math-reference.pdf) | [复算附录](answers/appendix/README.md) · [下载 ZIP](answers/XCreeperPa-LLM-math-appendix.zip) |
| 七图形不重叠放置 | [Lean 4 证明](lean/problem1/README.md) | [纯内核复现](lean/problem1/kernel/README.md) · [公理审计](lean/problem1/kernel/audit.txt) · [验证耗时](lean/problem1/kernel/performance.md) · [早期实验](lean/kernel-pilot/README.md) |
| 阶梯矩形移出 | [Lean 4 证明](lean/problem2/README.md) · [汇总定理](lean/problem2/Complete.lean) | [复现脚本](lean/problem2/build.py) · [小规模证书计时](lean/problem2/timings.csv) |
| 格图最短引导游走 | [Lean 4 基础证明](lean/problem3/Problem3.lean) · [35 步最优性证明](lean/problem3/Advanced.lean) | [证明思路、复现与公理审计](lean/problem3/README.md) |

## 开放策略

本项目遵循尽可能公开的原则。由于题面、参考答案及相关材料均已公开，测评存在数据污染的可能性。截至目前，尚未在实际测评中发现明确的数据污染现象。

## 开源协议与引用

本项目采用双协议发布（详见 [LICENSE](LICENSE)）：

- **题面、参考答案、文档、PDF、TeX 与图形**：[CC BY 4.0](LICENSE-CONTENT)
- **验证脚本、求解器、回放页面与其他源代码**：[MIT License](LICENSE-CODE)

如在评测报告、论文或公开讨论中使用本项目，请注明作者 **XCreeperPa** 与项目出处（亦可通过仓库根目录的 [CITATION.cff](CITATION.cff) 自动生成引用）：

- **Zenodo Concept DOI（始终指向最新版本）**：`10.5281/zenodo.24943624`（https://doi.org/10.5281/zenodo.24943624）
- **Zenodo `v2.2.0` DOI** · [10.5281/zenodo.25433937](https://doi.org/10.5281/zenodo.25433937)
- **Zenodo `v2.1.0` DOI** · [10.5281/zenodo.25269531](https://doi.org/10.5281/zenodo.25269531)
- **Zenodo `v2.0.0` DOI** · [10.5281/zenodo.25244636](https://doi.org/10.5281/zenodo.25244636)
- **Zenodo `v1.2.0` DOI**：`10.5281/zenodo.25243258`（https://doi.org/10.5281/zenodo.25243258）
- **Zenodo `v1.1.1` DOI**：`10.5281/zenodo.25202521`（https://doi.org/10.5281/zenodo.25202521）
- **Zenodo `v1.1.0` DOI**：`10.5281/zenodo.25159807`（https://doi.org/10.5281/zenodo.25159807）
- **Zenodo `v1.0.0` DOI**：`10.5281/zenodo.24943625`（https://doi.org/10.5281/zenodo.24943625）
