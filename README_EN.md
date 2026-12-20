[简体中文](README.md) | **English**

[![DOI](https://zenodo.org/badge/github/1487261293.svg)](https://doi.org/10.5281/zenodo.24943624)

# Math Puzzles for LLMs

Chinese title: *面向 LLM 的数学小题* · Author: **XCreeperPa**

This collection presents original mathematical and algorithmic challenges as puzzles. Each starts with familiar objects or simple rules and invites creative constructions, computation, natural-language arguments and formal proofs in Lean 4. The puzzles test whether large language models (LLMs) and their agent products (Agents) can construct valid examples, improve them, prove optimality or classify all solutions, and formalize proofs and visualize constructions.

## [v2.2.0](https://github.com/XCreeperPa/math-puzzles-for-llms/releases/tag/v2.2.0)

All 12 assessment items now have verified reference solutions. The new Lean 4 proof establishes that 35 charged steps are optimal for Problem 3.

Three original puzzles each have a basic and an advanced task. Each task has two assessment tracks with the same mathematical goal, giving 12 assessment items. Problems and solutions are in Simplified Chinese.

1. The LLM or Agent first solves the task in natural language. The first problem also requires SVG drawings. The second requires concrete motion sequences and animations.
2. After the solution is accepted, the same LLM or Agent receives **its own solution** and the official Lean 4 definitions and theorem statements. Advanced tasks may use completed basic results.

Each item needs a verified reference solution before evaluation starts. Any correct approach is welcome. Only completed work counts. Partial attempts may be archived. Computation and visualization remain a possible future track.

## Materials

- [Assessment matrix](V2.md) · [Review criteria](grading.md) · [Evaluation archive](evaluations/README.md)
- [Problems](problems/) · [Combined Markdown](面向 LLM 的数学小题.md) · [Problem booklet](output/pdf/XCreeperPa-LLM-math-problems.pdf)
- [Lean 4 starter for Problem 1](problems/lean/Problem1.lean) · [Verified proof](lean/problem1/README.md).
- [Problem 2 definitions](problems/lean/Problem2.lean) · [Verified proof and build instructions](lean/problem2/README.md). The proof checks continuous motion and bounds the number of moves by 69n for all n ≥ 3 and by 26n for n ≥ 43.
- [Lean 4 starter for Problem 3](problems/lean/Problem3.lean) · [Verified 35-step solution](lean/problem3/Problem3.lean) · [Optimality proof](lean/problem3/Advanced.lean) · [Reproduction and axiom audit](lean/problem3/README.md). Lean rules out every solution using 34 or fewer charged steps.
- [Reference solutions](answers/gpt-6.3-astra-high/解答.md) · [Reference PDF with attached ZIP](output/pdf/XCreeperPa-LLM-math-reference.pdf) · [Verification materials](answers/appendix/README.md)

The public collection is a diagnostic probe. Its problems and solutions are openly available, so results alone cannot establish performance on unseen tasks.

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
