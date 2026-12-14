[简体中文](README.md) | **English**

[![DOI](https://zenodo.org/badge/github/1487261293.svg)](https://doi.org/10.5281/zenodo.24943624)

# Math Puzzles for LLMs

Chinese Title: **面向 LLM 的数学小题**  
Author: **XCreeperPa**

An original collection of mathematical and algorithmic challenges presented in the form of intuitive puzzles. Each problem starts from concrete objects or simple, operable rules that are easy to understand, while encouraging creative construction, programmatic computation, and rigorous proof. The collection probes whether large language models can produce verifiable solutions—and go further to find distinct constructions, reduce operational cost, or prove optimality and complete classifications.

---

## Positioning & Open Release Policy

- **Original Diagnostic Probe**: All problems in this collection are **original**. The project is designed as a **diagnostic probe** for evaluating deep mathematical reasoning, construction, and proof capabilities in LLMs—not as a closed leaderboard benchmark.
- **High Openness**: To foster progress in LLM evaluation methodology, this repository openly releases **all problem statements, grading rubrics, complete reference solutions and proofs, compiled PDFs, XeLaTeX sources, and independently reproducible verification code and certificates**.
- **Language Policy**: **Simplified Chinese is the primary language** of this project. English is provided as a secondary language only for the project title and README. **Problem statements and reference solutions remain in their original Simplified Chinese and are not translated**, so as to preserve exact mathematical wording and avoid translation ambiguity.
- **Future Additions**: The current release (`v1.1.1`) includes 3 original problems, revised model solutions by GPT 6.3 Astra (high), a Lean 4 formalization of Problem 1 by GPT 6.3 Astra (persistent) with kernel-verified local rigidity certificates, and a verified partial-solution archive for DeepSeek v4.1 Flash 1214 (max). Additional problems and formalizations may be added in future versions and archived on Zenodo via GitHub Releases.

## Note on Data Contamination

> **This evaluation set is strictly a probe and is not itself contamination-resistant; however, optimizing specifically for this problem set is futile because the underlying problem-design paradigm is contamination-resistant.**

- **Not contamination-resistant as a static set**: Because all problem statements, full solutions, and verification programs are publicly released, this fixed collection cannot resist training-data contamination and should not be used as a closed scoring benchmark.
- **Why overfitting this set does not work**: What resists contamination is not this handful of public problem instances, but the **design philosophy behind them**—pairing simple, accessible rules with tiered Basic (constructive) and Advanced (strict optimality / uniqueness proof) goals, backed by objective, machine-checkable verification. Following the same paradigm, fresh problems and variants can be generated continually at low cost, making targeted optimization on this static probe ineffective.

## Preliminary Probe Observations

The following qualitative summary reflects **partial, non-systematic probe testing** conducted on **publicly available LLM Agent products existing at the time of release**. No formal or standardized benchmark evaluation has been performed yet:

| Model / Product Family | Probe Observation |
| --- | --- |
| **GPT** | Able to complete all problems |
| **Gemini** | Able to complete some problems |
| **Claude** | Not tested |
| **Chinese domestic models** | **DeepSeek v4.1 Flash 1214 (max)** (2026-12-14) completed part of the Basic tier (Problem 1 Basic passed; Problem 3 Basic reached a verified 36-step solution, 1 step above the 35-step optimum; Problem 2 and all Advanced proofs incomplete) |

## Problems (Simplified Chinese Originals)

Each problem specifies both **Basic** (基础) and **Advanced** (进阶) requirements:

| # | Problem (Original Chinese Title) | Focus | Markdown |
| :---: | --- | --- | --- |
| 1 | 七图形不重叠放置问题 (*Seven-Shape Non-Overlapping Placement*) | Continuous geometric packing, exact SVG specification, and 20D uniqueness proof | [1-seven-shape-placement.md](problems/1-seven-shape-placement.md) |
| 2 | 阶梯矩形移出问题 (*Staircase Rectangle Removal*) | Continuous rigid-body motion planning and asymptotically optimal $O(n)$ move construction | [2-staircase-rectangle-removal.md](problems/2-staircase-rectangle-removal.md) |
| 3 | 带可擦除方向标记的格图最短引导游走 (*Shortest Guided Walk with Erasable Direction Marks*) | State-erasing grid graph navigation, optimal 35-step walk, and SAT-backed lower bound proof | [3-grid-guidance-walk.md](problems/3-grid-guidance-walk.md) |

- **Compiled Problem Set PDF**: [output/pdf/XCreeperPa-LLM-math-problems.pdf](output/pdf/XCreeperPa-LLM-math-problems.pdf) (one page per problem)
- **Merged Markdown Collection**: [面向 LLM 的数学小题.md](面向%20LLM%20的数学小题.md) (regenerated via `python problems/merge_problems.py`)
- For single-problem testing, use the individual Markdown files under `problems/`.

## Complete Reference Solutions, Grading & Reproducible Appendix

- **Grading Rubric (Chinese)**: [answers/grading.md](answers/grading.md)
- [**Revised solutions by GPT 6.3 Astra (high) and verification code (Chinese)**](answers/gpt-6.3-astra-high/解答.md). GPT 6.3 Astra (high) independently completed the original solutions to all three problems in ChatGPT Codex within 30 minutes. A subsequent review corrected an error bound in Problem 1 and the order of translations in Problem 2.
- [**Partial solutions and verification record for DeepSeek v4.1 Flash 1214 (max) (Chinese)**](answers/deepseek-v4.1-flash-1214-max/README.md) (2026-12-14; original write-up in [解答.md](answers/deepseek-v4.1-flash-1214-max/解答.md)). Independently passed Problem 1 Basic (both exact placements and SVGs) and produced a verified 36-step walk for Problem 3 (1 step above the 35-step optimum, plus a verified SAT lower bound of $\ge 27$; note that the spaced string in `解答.md` drops the 3rd `E`, while the companion script and compact string pass official verification). Problem 2 and all Advanced requirements remain incomplete.
- v1.1.0 · [**Problem 1 Lean 4 Formalization by GPT 6.3 Astra (persistent)**](lean/problem1/README.md): Located under [lean/problem1/](lean/problem1/) ([Problem1.lean](lean/problem1/Problem1.lean) and 17 modules in `Seven/`). Built and verified from scratch on `Lean v4.36.0` + `Mathlib v4.36.0`, proving both `problem1_basic` (standard axioms only) and `problem1_advanced` (complete uniqueness classification, with 3 `native_decide` certificates and no `sorry` or custom axioms).
- [Problem 1 kernel verification experiments](lean/kernel-pilot/README.md) (2026-12-14). On main, both local certificates now use kernel checks. The advanced proof still uses `native_decide` for the global search.
- **Complete Reference Solutions PDF**: [output/pdf/XCreeperPa-LLM-math-reference.pdf](output/pdf/XCreeperPa-LLM-math-reference.pdf) (also embeds the full appendix archive)
- **Reproducible Appendix (Browsable)**: [answers/appendix/](answers/appendix/) (see [answers/appendix/README.md](answers/appendix/README.md))
- **Reproducible Appendix (ZIP Archive)**: [answers/XCreeperPa-LLM-math-appendix.zip](answers/XCreeperPa-LLM-math-appendix.zip), containing:
  - Problem 1: SVG packings, exact rational checker, fixed-four 9D classification, and zero-float 20D global uniqueness verifier & certificates.
  - Problem 2: Arbitrary-$n$ linear-step $O(n)$ motion generator, rigorous rational interval certificates, sample sequences, and an offline interactive animation.
  - Problem 3: Interactive step-by-step replay (HTML/JSON) of a 35-step optimal solution, plus the SAT encoding, full DIMACS CNF formula, and lower-bound verification scripts ruling out $\le 34$ steps.
- **XeLaTeX Sources**: [tex/](tex/) contains the full editable sources (`problems.tex` and `answers.tex`, compiled with XeLaTeX inside `tex/`).

## License & Citation

This repository is dual-licensed (see [LICENSE](LICENSE)):

- **Problems, reference solutions, documentation, PDFs, TeX sources, and figures**: [CC BY 4.0](LICENSE-CONTENT)
- **Verification scripts, solvers, replay tools, and other source code**: [MIT License](LICENSE-CODE)

If you use or reference this collection in evaluations, papers, or public discussions, please credit **XCreeperPa** and cite the repository (see [CITATION.cff](CITATION.cff)):

- **Zenodo Concept DOI (always resolves to the latest version)**: `10.5281/zenodo.24943624` (https://doi.org/10.5281/zenodo.24943624)
- **Zenodo `v1.1.1` DOI**: `10.5281/zenodo.25202521` (https://doi.org/10.5281/zenodo.25202521)
- **Zenodo `v1.1.0` DOI**: `10.5281/zenodo.25159807` (https://doi.org/10.5281/zenodo.25159807)
- **Zenodo `v1.0.0` DOI**: `10.5281/zenodo.24943625` (https://doi.org/10.5281/zenodo.24943625)
