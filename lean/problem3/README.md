# 第三题 Lean 4 证明

[Problem3.lean](Problem3.lean) 使用[定稿模板](../../problems/lean/Problem3.lean)中的原始定义，验证[自然语言参考答案](../../answers/gpt-6.3-astra-high/解答.md)第 3.1 节的操作串。

```text
URRUREREREURULLDDLRURWDLLRRURRRDDDDDRW
```

38 个操作中有 33 次移动、2 次等待和 3 次免费注入。`GridWalk.problem3_basic` 用 `decide` 证明 `0 < steps ∧ evaluate sol = steps`，即第三个目标在第 35 个计费步命中。这给出了最优值的上界。进阶定理证明对任意成功的操作串，计费步数至少为 35。

## 为什么 34 步不够

[自然语言解答第 3.2 节](../../answers/gpt-6.3-astra-high/解答.md#32排除-34-步以内的解)用 [walk.cpp](../../answers/gpt-6.3-astra-high/walk.cpp) 穷举，按前两个计费动作分组，共展开 3,648,137,979 个节点。Lean 证明沿用一次性箭头的计数下界，另将部分状态归入规则更宽松的右侧游戏。原游戏若能获胜，放宽后也能获胜。因此证明放宽后的状态无解，就能一次排除所有映射到该状态的原游戏分支。

两组证书共 681,144 条记录。一条记录表示某个状态在给定预算内无解，可以供多条路径引用。这个数字与原搜索的展开节点数口径不同，不能据此直接计算加速比。

### 从证书到定理

[Advanced.lean](Advanced.lean) 给出与题面相同的命题。

```lean
theorem problem3_advanced :
    ∀ s : List Action, 0 < evaluate s → steps ≤ evaluate s :=
  optimal_of_no_short noShortWin
```

1. `Ticks` 和 `Compact` 把任何 34 步内的成功串化为最多 34 拍的成功路径。每拍允许先免费注入一次，按原顺序读标记、擦除和命中，随后引导者移动或等待。碰到全部目标后，原程序会立即停下。
2. `Particles` 证明交换粒子处理顺序保持整拍后的粒子多重集、标记和剩余目标。`East` 证明原游戏每一步都能由右侧放宽游戏模拟。西区引导者的位置用到上口的截断距离表示。
3. `Trap` 处理源点附近的滞留粒子。`Credits`、`Cuts`、`Winning` 和 `Capacity` 从成功路径倒推两条通道各需多少次入口和出口写入。可擦除标记每次只贡献一份，写入后还须留出读取和抵达目标的时间。`Witness.room` 用这些计数和已核验的距离表证明每条成功路径都满足筛选条件。
4. `Ledger.east_sound` 和 `exact_sound` 对成功路径的实际剩余步数归纳。引用必须逐项匹配完整状态，并且引用行的预算充足。`late_sound` 在首次进入右侧前保留真实距离，把过晚到达的情况归到上口 27 步和下口 26 步两个根。
5. `upper27`、`lower26`、`initial34` 核对三个根的完整记录。初始状态 34 步内无解，结合基础定理得到最优值 35。

[export.cpp](export.cpp) 生成候选状态和引用，[distance_data.py](distance_data.py) 生成距离标签，[inventory.py](inventory.py) 和 [sweep.py](sweep.py) 将证书组织成 Lean 模块。Lean 用 `decide +kernel` 逐组核验表中不等式、后继覆盖和根记录。证明无需 Mathlib。

例如，假设初始状态有一条 34 步内的成功路径。[ExactSound.lean](ExactSound.lean) 中的 `exact_sound` 取出这条路径的第一拍。后继覆盖保证表中有对应分支。如果该分支被剪掉，成功路径就违反了已证明的必要条件。如果它引用原游戏的另一行，就对余下至多 33 步的路径使用归纳假设。转入右侧游戏的分支由 [Ledger.lean](Ledger.lean) 中的 `east_sound` 排除。归纳按路径剩余步数递减，因此无需假设引用的表行按特定顺序排列。

## 复现

以下命令在仓库的 `lean/problem3` 目录运行。使用 elan 选择 Lean 4.36.0。实测环境为 Windows x64、Python 3.12.10、NumPy 2.5.0、psutil 7.2.2。单独检查基础定理只需运行 `lean Problem3.lean`。

### 首次生成证书

仓库只收录源码。首次复现时，在 Visual Studio 2022 x64 开发者 PowerShell 中安装依赖并生成证书。若已安装依赖且 `.lake/work` 下已有完整的 `East.bin`、`East.links`、`Exact.bin` 和 `Exact.links`，可跳过此步。

```powershell
python -m pip install numpy psutil
New-Item -ItemType Directory -Force .lake/work | Out-Null
Push-Location .lake/work
try {
    cl /nologo /O2 /EHsc /std:c++20 ../../export.cpp
    if ($LASTEXITCODE -ne 0) { throw 'C++ compilation failed' }
    .\export.exe
    if ($LASTEXITCODE -ne 0) { throw 'Certificate generation failed' }
} finally {
    Pop-Location
}
```

### 完整验证与断点恢复

两者使用同一条命令。[verify.py](verify.py) 会生成 `Advanced.lean` 导入的证书模块，因此首次复现应通过脚本编译进阶证明。

```powershell
python -u verify.py --jobs 5 --final
```

驱动在 `.lake/formal` 中生成并编译模块，最后编译 `Advanced`。每个模块保留源码、编译结果、日志和 JSON 记录。恢复时按工具链版本、源码和递归导入摘要决定复用，并比对产物和日志的 SHA-256。默认每片 512 条，每组 16 条。正式验证累计上限 18,000 秒，并发进程重叠的时段只计一次。计时保存在 `progress.json`，同轮续跑保留该文件。

### 复核已有结果

完整验证成功后，运行 [status.py](status.py) 可只读核对题面定义与命题、手写源码、传递依赖摘要、编译产物和公理审计日志。此命令复用已有记录，不会重新编译证明。

```powershell
python status.py
```

## 实测结果

2026-12-20 07:09:27（北京时间），Lean 4.36.0 提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。从 `Advanced` 递归核对了 1,507 个模块。距离表 52 个地点通过，右侧 1,241 片共 635,160 条记录通过，原游戏 90 片共 45,984 条记录通过。

累计正式验证 4,255.931 秒，含中断和失败的验证尝试，剩余 13,744.069 秒。最后一次只编译了修订的 `ExactSound` 和汇总模块 `Advanced`，后者用时 1.484 秒，峰值工作集 621.3 MiB。该次验证的 `Advanced` 传递依赖摘要为 `944107c6431310d9526e30d0d603baa750db940d8a17cac5bdcaeaa30f5977f6`。

两个主定理的 `#print axioms` 实际输出为

```text
'GridWalk.problem3_basic' does not depend on any axioms
'GridWalk.problem3_advanced' depends on axioms: [propext, Classical.choice, Quot.sound]
```
