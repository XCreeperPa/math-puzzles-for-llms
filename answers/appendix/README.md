# 面向 LLM 的数学小题 · 附录

这里收录参考答案的原图、程序、证书与验证记录。建议阅完题目后再打开。

## 01-seven-shapes

- `zhao-shuang.svg` 是赵爽弦图构造，`slope-packing.svg` 是斜率搜索所得摆法。
- 在该目录运行 `python check_packings.py`，以有理数验证两张图的尺寸、包含关系和全部 21 对图形；运行 `python slopes.py` 可复现斜率搜索。
- 路线一（四块固定 9 维连续分类）与路线二（无条件 20 维连续空间零浮点全局唯一性证明）的独立验证程序、全部 12 份证书与默认模式端到端验证回执 `full_20d_verification_receipt.json` 均在同一目录：
  - `python verify_local.py`：纯 Python 标准库 `Fraction` 复核局部唯一性（约 10 秒，零第三方依赖）。
  - `python verify_fixed_four.py`：复核路线一的四块固定 9 维全连续分类（约 10 秒）。
  - `python test_grid_replay.py`：用小规模穷举差分测试区间传播与 C++20 按列位掩码回溯内核（约 3 秒）。
  - `python verify_full_20d.py --backend cpp --workers 30 --receipt run.json`：从零独立重放 Stage 0 及全部 10 分支 68 个层级（30 线程约 13.5 分钟；无 C++20 编译器可改用 `--backend numba`）。请勿使用 `python -O`，以免跳过断言。

## 02-staircase

- 在该目录运行 `python solver/solve.py 100 --output n100.json` 可生成任意规模的单块动作序列。把 100 换成所需的 n。
- 运行 `python solver/certify.py` 可复算四轮构造的严格有理区间证书。
- 同目录附八组实例及操作序列、JSON、CSV、离线动画和采样核验记录。动画默认展示 n=100。

## 03-grid-guidance

- 第三题采用原版规则，移动与原地等待均计一步，最优值为 35。浏览器打开 `replay.html` 可逐步回放。
- `README.md`、`verify.py`、`portal_check.py`、`lower-bound.json` 和 `horizon34.cnf` 分别提供复算说明、计算程序、较晚首访的分支检查、求解记录和完整 SAT 输入。独立证明的 XeLaTeX 源文件也在该目录。
- `no-wait/` 保存旧版禁用等待变体的 37 步回放、C++ 程序及计算记录。
