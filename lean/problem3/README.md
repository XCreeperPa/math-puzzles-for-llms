# 第三题基础参考证明

[Problem3.lean](Problem3.lean) 使用[定稿模板](../../problems/lean/Problem3.lean)中的原始定义，验证[自然语言参考答案](../../answers/gpt-6.3-astra-high/解答.md)第 3.1 节的操作串。

```text
URRUREREREURULLDDLRURWDLLRRURRRDDDDDRW
```

38 个操作中有 33 次移动、2 次等待和 3 次免费注入。`GridWalk.problem3_basic` 用 `decide` 证明 `0 < steps ∧ evaluate sol = steps`，即第三个目标在第 35 个计费步命中。这给出了最优值的上界。排除 34 步以内的解属于进阶任务。

## 复现

使用 Lean 4.36.0，无需 Mathlib。从仓库根目录执行

```console
cd lean/problem3
lean Problem3.lean
```

文件末尾的 `#print axioms` 应输出

```text
'GridWalk.problem3_basic' does not depend on any axioms
```
