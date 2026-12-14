**简体中文** | [English](README_EN.md)

[![DOI](https://zenodo.org/badge/github/1487261293.svg)](https://doi.org/10.5281/zenodo.24943624)

<!-- PROBLEM_HEADER_START -->
# 面向 LLM 的数学小题

出题人 **XCreeperPa**

一组原创的、以谜题和挑战的形式呈现的数学与算法难题。每道题从直观的对象或可操作的规则出发，题意容易理解，鼓励用创造性构造、编程计算和严格论证来求解。题集考查大语言模型能否给出可核验的解，并进一步找到不同的构造、降低操作成本，或证明最优性与完整分类。
<!-- PROBLEM_HEADER_END -->

> **English Title**: *Math Puzzles for LLMs*

---

## 项目定位与开放策略

- **原创探针测试**：本项目全部题目均为原创，定位为面向大语言模型深度推理、构造与证明能力的**探针测试（Diagnostic Probe）**，而非封闭式打榜题库。
- **高开放度开源**：为促进 LLM 数学与算法测评方法的发展，本项目完整公开**全部题目、评阅标准、完整参考答案与证明、PDF 与 XeLaTeX 源码，以及机器可复算的验证代码与证书**。
- **语言策略**：本项目以**简体中文**为第一语言，仅对项目名称与 README 提供英文版本（[README_EN.md](README_EN.md)）作为第二语言；**题目正文与参考答案保持中文原文，不提供英文翻译**。
- **持续演进**：当前版本（`v1.1.1`）收录 3 道原创题（含 GPT 6.3 Astra (high) 三题解答修订版、第 1 题 Lean 4 形式化证明及局部证书内核验证进展，以及 DeepSeek v4.1 Flash 1214 (max) 探针测评归档），后续可能视情况继续扩充新题，并通过 GitHub Release 同步归档至 Zenodo。

## 关于数据污染的说明

> **本测评集仅为探针，本身不抗污染；但针对这套题目做专项优化是无效的，因为背后的命题思路本身是抗污染的。**

- **静态题集本身不抗污染**：由于题面、完整解答、证明过程及验证程序均已公开发布，这套具体题目本身不具备防数据污染能力，不应被当作长期封闭跑分榜单使用。
- **专项优化/过拟合无效**：真正具备抗污染能力的不是这几道已公开的题目实例，而是这套题背后的**设计范式**——从极易理解的直观规则出发，将“基础可行构造”与“进阶最优性/唯一性严格证明”分层，并确保答案与证明具备客观、可独立复算的核验闭环。沿用同一思路可以持续构造新的题目与变体，因此仅对当前公开探针集做针对性优化并无实际意义。

## 部分探针测评概况

以下记录基于**发布时已存在的公开 LLM Agent 产品**进行的部分探针测试观察，**尚未形成系统的、统一条件的基准评估**，仅供参考：

| 模型 / 产品系列 | 探针观察结果 |
| --- | --- |
| **GPT** | 可以完成全部题目 |
| **Gemini** | 可以完成部分题目 |
| **Claude** | 暂未测试 |
| **国产模型** | **DeepSeek v4.1 Flash 1214 (max)**（2026-12-14）可完成部分基础题（第 1 题基础通过，第 3 题基础给出 36 步合法解、距最优 35 步差 1 步；第 2 题及全部进阶证明未完成） |

## 题面

当前版本包含以下 3 道原创题，每题均设**基础**与**进阶**两档作答要求：

| 编号 | 题目 | 核心考查方向 | Markdown |
| :---: | --- | --- | --- |
| 1 | 七图形不重叠放置问题 | 连续几何构造、SVG 精确表达与 20 维空间唯一性证明 | [1-seven-shape-placement.md](problems/1-seven-shape-placement.md) |
| 2 | 阶梯矩形移出问题 | 连续刚体运动规划与 $O(n)$ 步数渐近最优构造 | [2-staircase-rectangle-removal.md](problems/2-staircase-rectangle-removal.md) |
| 3 | 带可擦除方向标记的格图最短引导游走 | 含状态擦除的受限图搜索、最短路构造与下界证明 | [3-grid-guidance-walk.md](problems/3-grid-guidance-walk.md) |

- **排版题册 PDF**：[output/pdf/XCreeperPa-LLM-math-problems.pdf](output/pdf/XCreeperPa-LLM-math-problems.pdf)（每题一页，适合直接阅读或投喂测试）
- **整本合并版 Markdown**：[面向 LLM 的数学小题.md](面向%20LLM%20的数学小题.md)（可运行 `python problems/merge_problems.py` 重新生成）
- 逐题测试时，可以直接使用 `problems/` 目录下对应的单题 Markdown。

## 参考答案、评阅标准与复算附录

- **评阅标准**：[answers/grading.md](answers/grading.md)
- [**GPT 6.3 Astra（high）三题解答（修订版）及复算程序**](answers/gpt-6.3-astra-high/解答.md)。模型在 ChatGPT Codex 上独立完成三题原解答，总用时不超过 30 分钟。复核后修正了第一题的误差界和第二题的平移顺序。
- [**DeepSeek v4.1 Flash 1214 (max) 探针测评归档与复核说明**](answers/deepseek-v4.1-flash-1214-max/README.md)（2026-12-14，原解答见 [解答.md](answers/deepseek-v4.1-flash-1214-max/解答.md)）。模型完成第 1 题基础要求（两种精确合法摆法及 SVG）与第 3 题 36 步合法构造（距最优 35 步差 1 步，另经 SAT 证得下界 $\ge 27$ 步；主文档展示串漏抄 1 个 `E`，配套回放脚本与紧凑串已通过官方复核）；第 2 题及三题进阶要求均未完成。
- v1.1.0 · [**第 1 题 Lean 4 形式化证明（由 GPT 6.3 Astra (persistent) 完成）**](lean/problem1/README.md)：位于 [lean/problem1/](lean/problem1/)（主文件 [Problem1.lean](lean/problem1/Problem1.lean) 及 `Seven/` 下 17 个模块），基于 `Lean v4.36.0` + `Mathlib v4.36.0` 完整证明基础定理 `problem1_basic`（仅依赖标准公理）与进阶唯一性定理 `problem1_advanced`（含 3 处 `native_decide` 计算证书，无 `sorry` 与自定义公理），已从零全量编译复核通过。
- [第 1 题纯内核验证阶段记录](lean/kernel-pilot/README.md)（2026-12-14）。主分支已将两处局部证书改为内核检查，进阶证明仍有一处全局 `native_decide`。
- **完整参考答案册 PDF**：[output/pdf/XCreeperPa-LLM-math-reference.pdf](output/pdf/XCreeperPa-LLM-math-reference.pdf)（已内嵌完整复算附录 ZIP）
- **复算附录（在线浏览）**：[answers/appendix/](answers/appendix/)（说明见 [answers/appendix/README.md](answers/appendix/README.md)）
- **复算附录（打包下载）**：[answers/XCreeperPa-LLM-math-appendix.zip](answers/XCreeperPa-LLM-math-appendix.zip)，内含：
  - 第 1 题：SVG 摆法图、有理数验算程序、四块固定 9 维分类与零浮点 20 维全局唯一性验证程序及证书；
  - 第 2 题：任意规模 $O(n)$ 单块动作生成器、严格有理区间证书、多规模操作序列与离线交互动画；
  - 第 3 题：35 步最优解逐步回放页面（HTML/JSON）、排除 34 步以内的 SAT 编码、完整 DIMACS 公式与验证脚本。
- **XeLaTeX 源码**：[tex/](tex/) 保留题册与参考答案册的完整可编辑源码。在 `tex/` 目录分别使用 XeLaTeX 编译 `problems.tex` 与 `answers.tex` 即可重新生成 PDF。

## 仓库结构

```text
.
├── README.md                                     # 中文主说明
├── README_EN.md                                  # English README
├── 面向 LLM 的数学小题.md                          # 合并版题集 Markdown
├── problems/                                     # 逐题 Markdown 与合并脚本
├── answers/
│   ├── grading.md                                # 评阅标准
│   ├── gpt-6.3-astra-high/                       # GPT 6.3 Astra (high) 解答修订版、图示、动画与复算程序
│   ├── deepseek-v4.1-flash-1214-max/             # DeepSeek v4.1 Flash 1214 (max) 部分成果归档与复核说明
│   ├── appendix/                                 # 解压后的复算程序、证书与回放
│   └── XCreeperPa-LLM-math-appendix.zip          # 打包版复算附录
├── lean/
│   └── problem1/                                 # 第 1 题 Lean 4 形式化证明（GPT 6.3 Astra (persistent)）
├── output/pdf/                                   # 题册与参考答案册 PDF
├── tex/                                          # XeLaTeX 源文件
├── LICENSE / LICENSE-CONTENT / LICENSE-CODE      # 开源协议
├── CITATION.cff                                  # 引用元数据
└── .zenodo.json                                  # Zenodo 归档元数据
```

## 开源协议与引用

本项目采用双协议发布（详见 [LICENSE](LICENSE)）：

- **题面、参考答案、文档、PDF、TeX 与图形**：[CC BY 4.0](LICENSE-CONTENT)
- **验证脚本、求解器、回放页面与其他源代码**：[MIT License](LICENSE-CODE)

如在评测报告、论文或公开讨论中使用本项目，请注明作者 **XCreeperPa** 与项目出处（亦可通过仓库根目录的 [CITATION.cff](CITATION.cff) 自动生成引用）：

- **Zenodo Concept DOI（始终指向最新版本）**：`10.5281/zenodo.24943624`（https://doi.org/10.5281/zenodo.24943624）
- **Zenodo `v1.1.1` DOI**：`10.5281/zenodo.25202521`（https://doi.org/10.5281/zenodo.25202521）
- **Zenodo `v1.1.0` DOI**：`10.5281/zenodo.25159807`（https://doi.org/10.5281/zenodo.25159807）
- **Zenodo `v1.0.0` DOI**：`10.5281/zenodo.24943625`（https://doi.org/10.5281/zenodo.24943625）
