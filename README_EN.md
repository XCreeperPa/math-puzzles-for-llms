[简体中文](README.md) | **English**

[![DOI](https://zenodo.org/badge/github/1487261293.svg)](https://doi.org/10.5281/zenodo.24943624)

# Math Puzzles for LLMs

Chinese title: *面向 LLM 的数学小题* · Author: **XCreeperPa**

This collection presents original mathematical and algorithmic challenges as puzzles. Each starts with familiar objects or simple rules and invites creative constructions, computation, natural-language arguments and formal proofs in Lean 4. The puzzles test whether large language models (LLMs) and their agent products (Agents) can construct valid examples, improve them, prove optimality or classify all solutions, and formalize proofs and visualize constructions.

## [v2.2.0](https://github.com/XCreeperPa/math-puzzles-for-llms/releases/tag/v2.2.0)

All 12 assessment items now have verified reference solutions. The new Lean 4 proof establishes that 35 charged steps are optimal for Problem 3.

## How evaluation works

Each of the three puzzles has a basic task and an advanced task. Each task has two assessment tracks with the same mathematical goal, giving 12 assessment items in total. The problems and solutions are in Simplified Chinese.

1. The LLM or agent first solves the task in natural language. Problem 1 also requires SVG drawings. Problem 2 requires concrete motion sequences and animations. Computation and visualization are not scored separately.
2. Once the solution passes review, the same LLM or agent receives **its own solution** and the official Lean 4 definitions and theorem statements to formalize the proof. Advanced tasks may build on completed basic tasks.

Evaluation begins only after a reference solution has been verified for the item. Any correct approach is welcome.

**Each item is scored independently.** Only complete solutions receive credit. There is no partial credit. Incomplete submissions may be archived.

[Assessment matrix and procedure](V2.md) · [Review criteria](grading.md) · [Evaluation archive](evaluations/README.md)

## Problems and Lean 4 templates

| Problem | Basic task | Advanced task | Lean 4 template |
| --- | --- | --- | --- |
| [Packing seven shapes without overlap](problems/1-seven-shape-placement.md) | Give two inequivalent arrangements | Prove the classification is complete | [Problem1.lean](problems/lean/Problem1.lean) |
| [Removing rectangles from a staircase](problems/2-staircase-rectangle-removal.md) | Construct legal motions for every size | Prove a linear upper bound on the number of moves | [Problem2.lean](problems/lean/Problem2.lean) |
| [Shortest guided walk on a grid](problems/3-grid-guidance-walk.md) | Give a valid action sequence | Find a shortest walk and prove optimality | [Problem3.lean](problems/lean/Problem3.lean) |

[Problem booklet (PDF)](output/pdf/XCreeperPa-LLM-math-problems.pdf) · [Combined Markdown](面向 LLM 的数学小题.md)

## Reference solutions

All 12 assessment items have verified reference solutions. None of the puzzles are open problems.

XCreeperPa and several versions of GPT jointly produced most of the natural-language solutions. GPT 6.3 Astra produced most of the Lean 4 proofs.

| Material | Reference solutions | Reproduction and verification |
| --- | --- | --- |
| Natural-language solutions for all three puzzles | [Revised solutions](answers/gpt-6.3-astra-high/解答.md) · [Solution booklet with embedded appendix (PDF)](output/pdf/XCreeperPa-LLM-math-reference.pdf) | [Verification appendix](answers/appendix/README.md) · [Download ZIP](answers/XCreeperPa-LLM-math-appendix.zip) |
| Seven shapes | [Lean 4 proof](lean/problem1/README.md) | [Kernel verification](lean/problem1/kernel/README.md) · [Axiom audit](lean/problem1/kernel/audit.txt) · [Timings](lean/problem1/kernel/performance.md) · [Pilot experiments](lean/kernel-pilot/README.md) |
| Staircase rectangles | [Lean 4 proof](lean/problem2/README.md) · [Main theorems](lean/problem2/Complete.lean) | [Build script](lean/problem2/build.py) · [Certificate timings for small cases](lean/problem2/timings.csv) |
| Guided grid walk | [Basic Lean 4 proof](lean/problem3/Problem3.lean) · [Proof that 35 charged steps are optimal](lean/problem3/Advanced.lean) | [Proof outline, reproduction and axiom audit](lean/problem3/README.md) |

## Openness and data contamination

We aim to make as much of the project public as possible. The published problems, reference solutions and supporting materials could appear in model training data. So far, we have observed no clear evidence of such contamination in our evaluations.

## License & Citation

This repository is dual-licensed (see [LICENSE](LICENSE)):

- **Problems, reference solutions, documentation, PDFs, TeX sources, and figures**: [CC BY 4.0](LICENSE-CONTENT)
- **Verification scripts, solvers, replay tools, and other source code**: [MIT License](LICENSE-CODE)

If you use or reference this collection in evaluations, papers, or public discussions, please credit **XCreeperPa** and cite the repository (see [CITATION.cff](CITATION.cff)):

- **Zenodo Concept DOI (always resolves to the latest version)**: `10.5281/zenodo.24943624` (https://doi.org/10.5281/zenodo.24943624)
- **Zenodo `v2.2.0` DOI** · [10.5281/zenodo.25433937](https://doi.org/10.5281/zenodo.25433937)
- **Zenodo `v2.1.0` DOI** · [10.5281/zenodo.25269531](https://doi.org/10.5281/zenodo.25269531)
- **Zenodo `v2.0.0` DOI** · [10.5281/zenodo.25244636](https://doi.org/10.5281/zenodo.25244636)
- **Zenodo `v1.2.0` DOI**: `10.5281/zenodo.25243258` (https://doi.org/10.5281/zenodo.25243258)
- **Zenodo `v1.1.1` DOI**: `10.5281/zenodo.25202521` (https://doi.org/10.5281/zenodo.25202521)
- **Zenodo `v1.1.0` DOI**: `10.5281/zenodo.25159807` (https://doi.org/10.5281/zenodo.25159807)
- **Zenodo `v1.0.0` DOI**: `10.5281/zenodo.24943625` (https://doi.org/10.5281/zenodo.24943625)
