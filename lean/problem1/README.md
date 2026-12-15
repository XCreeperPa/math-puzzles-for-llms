# 第 1 题 Lean 4 形式化证明（七图形不重叠放置问题）

**第 1 题 Lean 4 证明由 GPT 6.3 Astra 完成。** `v1.2.0` 已在 Lean 4.36.0 和 Mathlib 4.36.0 下完成基础与进阶定理的纯内核验证。全量构建用时约 4 小时 48 分钟，详见[性能记录](kernel/performance.md)。

从仓库根目录运行[纯内核构建](kernel/README.md)，使用随附证书即可复现。

```powershell
python -u -B lean/problem1/kernel/run.py full --jobs 6
```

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

## 纯内核构建的公理依赖

```text
'problem1_basic' depends on axioms: [propext, Classical.choice, Quot.sound]
'problem1_advanced' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[公理审计记录](kernel/audit.txt)也列出了各层、细化步骤和全局覆盖定理的输出。

## 常规 Lake 构建的公理依赖

保留原有的快速复现方式。它与纯内核构建使用相同的题目定义和最终定理，区别在于全局覆盖的证明。以下为常规构建的输出。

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

## 常规 Lake 构建的主证明模块结构（共 18 个 `.lean` 文件）

- **题目定义与基础定理**：`Seven/Basic.lean`
- **全局区间搜索与覆盖性证明**：`Seven/Engine.lean`、`Seven/Search.lean`、`Seven/Certificate.lean`、`Seven/Vector.lean`、`Seven/Arc.lean`、`Seven/Fan.lean`、`Seven/Grid.lean`、`Seven/Global.lean`
- **欧氏等距桥接与对称规范化**：`Seven/Bridge.lean`、`Seven/Normalize.lean`
- **局部刚性与二阶相切唯一性**：`Seven/Motion.lean`、`Seven/Stress.lean`、`Seven/Data.lean`、`Seven/Rigidity.lean`、`Seven/Residual.lean`、`Seven/Tangent.lean`
- **最终汇总**：`Problem1.lean`

## 常规 Lake 构建的复现方式

环境要求：`leanprover/lean4:v4.36.0`（见 `lean-toolchain`）及 Mathlib `v4.36.0`。

1. 使用 Lake（标准方式）：
   ```bash
   lake exe cache get
   lake build
   ```
2. 加速 `Seven/Certificate.lean`（可选）：
   `Seven/Engine.lean` 仅依赖 `Std`，可先通过 `lean -c Engine.c Seven/Engine.lean` 与 `leanc -shared -O2 Engine.c -o Engine.dll`（Linux/macOS 为 `.so`/`.dylib`）编译为原生动态库，再在编译 `Seven/Certificate.lean` 时传入 `--load-dynlib=...`，实测全量从零编译约 4–5 分钟。
