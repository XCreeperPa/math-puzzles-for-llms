# 第 1 题 Lean 4 形式化证明（七图形不重叠放置问题）

v1.1.0 发布时，本目录收录第 1 题（《七图形不重叠放置问题》）基础与进阶要求的完整 **Lean 4** 形式化证明，由 **GPT 6.3 Astra (persistent)** 完成，并在 `Lean v4.36.0` + `Mathlib v4.36.0` 环境下从零全量编译复核通过（零 `sorry`、零自定义 `axiom`、零警告）。

主分支已将 `stress_one` 和 `stress_two` 改为 `decide +kernel`。2026-12-14 重编下游依赖链后，进阶定理仅剩全局搜索的一处原生计算依赖。详见[实验记录、证明边界和复现包](../kernel-pilot/README.md)。

## 证明结论

- **基础要求（`problem1_basic`，[Seven/Basic.lean](Seven/Basic.lean)）**：
  显式构造两种合法放置 `sol₁`、`sol₂`，证明 `IsValid sol₁ ∧ IsValid sol₂ ∧ ¬ SamePlacement sol₁ sol₂`。
- **进阶要求（`problem1_advanced`，[Problem1.lean](Problem1.lean)）**：
  证明除整体旋转、镜像及交换 `F`/`G` 外不存在第三种合法放置：
  ```lean
  theorem problem1_advanced :
      ∀ (P : Placement), IsValid P →
        SamePlacement P sol₁ ∨ SamePlacement P sol₂
  ```

## 公理依赖（`#print axioms` 实测输出）

```text
'problem1_basic' depends on axioms: [propext, Classical.choice, Quot.sound]
'problem1_advanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Seven.certificate._native.native_decide.ax_1_1]
```

说明：
- `problem1_basic` 仅依赖 Lean 标准公理，未使用 `native_decide`。
- `problem1_advanced` 涉及两类有限计算证书，其中仅全局搜索仍使用 `native_decide`：
  1. `Seven.certificate`（[Seven/Certificate.lean](Seven/Certificate.lean)）：执行 `Seven.Engine` 中的 10 轮全局分支定界与区间搜索（完全从初始参数自算，不读外部数据文件）。
  2. `Seven.stress_one` / `Seven.stress_two`（[Seven/Data.lean](Seven/Data.lean)）：使用 `decide +kernel` 验证两组解附近局部刚性的线性规划对偶权重证书。

## 主证明模块结构（共 18 个 `.lean` 文件）

- **题目定义与基础定理**：`Seven/Basic.lean`
- **全局区间搜索与覆盖性证明**：`Seven/Engine.lean`、`Seven/Search.lean`、`Seven/Certificate.lean`、`Seven/Vector.lean`、`Seven/Arc.lean`、`Seven/Fan.lean`、`Seven/Grid.lean`、`Seven/Global.lean`
- **欧氏等距桥接与对称规范化**：`Seven/Bridge.lean`、`Seven/Normalize.lean`
- **局部刚性与二阶相切唯一性**：`Seven/Motion.lean`、`Seven/Stress.lean`、`Seven/Data.lean`、`Seven/Rigidity.lean`、`Seven/Residual.lean`、`Seven/Tangent.lean`
- **最终汇总**：`Problem1.lean`

## 复现方式

环境要求：`leanprover/lean4:v4.36.0`（见 `lean-toolchain`）及 Mathlib `v4.36.0`。

1. 使用 Lake（标准方式）：
   ```bash
   lake exe cache get
   lake build
   ```
2. 加速 `Seven/Certificate.lean`（可选）：
   `Seven/Engine.lean` 仅依赖 `Std`，可先通过 `lean -c Engine.c Seven/Engine.lean` 与 `leanc -shared -O2 Engine.c -o Engine.dll`（Linux/macOS 为 `.so`/`.dylib`）编译为原生动态库，再在编译 `Seven/Certificate.lean` 时传入 `--load-dynlib=...`，实测全量从零编译约 4–5 分钟。
