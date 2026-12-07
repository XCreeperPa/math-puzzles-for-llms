# 迹园第三关 · 原版规则下的 35 步最优性

移动和等待均计一步，E 免费。三个格图目标均须命中。

## 上界

在浏览器中打开 `replay.html`，选择“回放 35 步解”或“单步回放”。上、右、下、左分别记为 U、R、D、L，W 表示等待。

```text
URURRRDRUU E R E U E LLDDLRR W LLRURRR W RDDDDDU
```

`replay.json` 是浏览器直接执行原版关卡所得的逐操作轨迹。三个 E 位于第 10、11、12 步结束后，两次 W 位于第 20、28 步。第 30、33、35 步分别命中上、中、下目标。

## 下界复算

使用 Python 3.10 或更新版本。实际计算使用 Python 3.12 和 PySAT 的 CaDiCaL 1.9.5 后端。

```console
python -m pip install python-sat==1.9.dev25
python verify.py 34 --workers 4
python verify.py 35 --witness URURRRDRUUEREUELLDDLRRWLLRURRRWRDDDDDU
```

第一条验证命令完整覆盖 106 组、6,572 种时间安排，最终结果为 UNSAT。第二条将包括注入时刻在内的整条 35 步见证固定，结果为 SAT。正例也可换成视频中的 36 步串：

```console
python verify.py 36 --witness EUURRRRURRRRDDDELLLLEUULRUWDLRDDDDRRRRR
```

`lower-bound.json` 保存了覆盖全部时间安排的求解结果，包括直接逐个检验全部 6,572 个时间三元组的 106 组记录（direct_crosscheck），以及对 19 个晚到分支的另一种完整验算。`horizon34.cnf` 是未分组的完整 DIMACS 基础公式，可直接交给独立 SAT 求解器。以下命令重新生成它，SHA-256 为 `5e16d91e22066c04bcef6abf34ee02dabdb7d25675aa968b965455b0ab92fbc3`（复算环境和上述 PySAT 版本，使用 LF 换行）。

```console
python verify.py 34 --dimacs regenerated.cnf
```

## 较晚到达上方目标的分支

按玩家首次经过三个目标格的次序和时刻分组。普通流程直接逐个检查时间三元组。上中下顺序、第一次到上花的时刻为 25、26、27 的三组可按上口通过数验算。

令内侧区域为全部可通行的 x≤4 格，以及 (5,2)、(5,4)。按粒子第一次离开该区域时所用出口分类。经上口的粒子必须先使用 (4,2)→(5,2)，再从 (5,2) 向外走。经下口的粒子必须先使用 (3,4)→(4,4)，再从 (5,4) 向外走。这四类写入都出自易碎格。所以若 k 颗粒子走上口，四项写入的最低次数为 k、k、3−k、3−k。

玩家首次到达上花的时刻为 a。从这时起才去写其中一笔 p→q，该粒子最早在 a+d(上花,p)+2+min_g d(q,g) 抵达目标。从所有相关有向边取最小，结果为 a+11。对 a≥25，这已超过 34 步，故所有必要的写入都必须在初次到达上花以前或当步完成。

`portal_check.py` 用分层动态规划记录付费步数、玩家位置和四项计数（计满即截断）。它从源点开始，经合法移动或等待推进，剔除未曾到达目标层的路径。布尔变量把剩余路径与同一份逐拍公式联结。程序还追踪每颗粒子的首次越界，与所选 k 对齐。每个真实解都能填入一条相应的动态规划路径。每个 a 检查 k=0、1、2、3，全部为 UNSAT。也可单独运行 `python portal_check.py 34 27` 等命令复现，或运行 `python verify.py 34 --workers 4 --direct` 逐个检查全部 6,572 个时间三元组。

`proof.tex` 和 `shared.tex` 是独立参考答案的 XeLaTeX 源文件。
