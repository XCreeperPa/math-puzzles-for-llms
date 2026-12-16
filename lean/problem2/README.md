# 第二题阶梯矩形移出问题的 Lean 4 证明

[Complete.lean](Complete.lean) 证明了[原题](../../problems/lean/Problem2.lean)中的两个命题。

- `Staircase.problem2_basic : Basic` 对每个 n ≥ 3 都存在合法解。
- `Staircase.problem2_advanced : Advanced` 给出统一函数 `Staircase.solve`，对所有 n ≥ 3 都满足 `IsSolution`，操作数至多 69n。

[Large.lean](Large.lean) 中的 `Staircase.large` 为所有 n ≥ 43 构造至多 26n 步的解。证明按阶段组合有限操作序列。统一函数在大规模分支用 `Classical.choose` 选取该存在性证明的见证，未要求生成可执行程序。

## 小规模分支

[Small.lean](Small.lean) 中的 `Staircase.small` 证明，对于每个 3 ≤ n ≤ 42，`solveSmall n` 从[原题](../../problems/lean/Problem2.lean)规定的初始布局出发，逐步合法，最终移出全部矩形，且操作数不超过 69n。

[Sound.lean](Sound.lean) 中的 `Cert.check_sound` 适用于任意通过检查的证书。它保证 `decode n ops` 满足原题的 `IsSolution`，实际步数等于声明的 cost，且 cost ≤ 69n。解码器通过坐标差生成平移，通过转心、角度和编号生成旋转，使用原题的实数类型。

## 完整复现

环境为 Lean 4.36.0、同版本 Mathlib（已经构建好依赖）和 Python 3。需能在命令行使用 elan。在本目录运行以下命令，指定 Mathlib 仓库路径。默认路径为用户主目录下的 `.elan/mathlib4-stable`。

```powershell
python -u build.py --mathlib "$HOME/.elan/mathlib4-stable"
```

脚本先从 Python 生成每例的 Lean 源文件，再串行执行 `decide +kernel` 并保存各模块，最后从原题源文件开始编译证明和汇总定理。所有构建产物位于 .lake。脚本检查每个实例、通用定理和汇总定理的公理依赖。可以使用 `--stage cases` 只生成和核验证书，或在证书模块已生成且检查器未变时用 `--stage proof` 重建证明。已有完整小规模构建产物且依赖没有变化时，可用 `--stage large` 重建大规模分支和最终定理。更改 Cert.lean 或证书生成逻辑后请完整重建。

## 大规模构造

取 q = ⌊(n−2)/2⌋、m = n−q，因此 q+2 ≤ m ≤ q+3。按初始行自下而上从 0 编号。每阶段按最多 n 个编号估算步数，未参与的编号不产生操作。

| 阶段 | 上界 | 证明文件 |
|---|---:|---|
| 短条入库，单位正方形也用相同的两次转向 | 5n | [Tilt](Tilt.lean)、[Cache](Cache.lean) |
| 从上往下抬升长条，再清空缓存 | 5n | [Lift](Lift.lean) |
| 长条四轮重排与转向，每轮至多两遍平移和一遍旋转 | 12n | [Axis](Axis.lean)、[Angles](Angles.lean)、[Prepare](Prepare.lean) |
| 竖条排齐、依次对准缺口并退出 | 4n | [Large](Large.lean) |

[Route](Route.lean) 负责把每块的连续安全性组合成整套操作序列。[Block](Block.lean) 给出平移、绕固定点旋转和自动取走的几何引理。每次操作都要满足原题在整个闭时间区间上的要求。

采用[参考答案第 4、5 节](../../answers/appendix/02-staircase/参考答案.md)的批量缓存与四轮转向思路，转角和重排坐标有所调整。下表列出每轮结束时长边的方向（以正弦值表示）以及转轴。坐标按原始编号 i 计算。

| 轮次 | 结束角的正弦 | 转轴横坐标 | 转轴纵坐标 |
|---|---:|---|---|
| 1 | 0.45 | n − max(1,i) | i = 0 时取 q，其余取 q+i+1 |
| 2 | 0.67 | n − 1 − i | 1 + 0.67(n−1) + 0.62i |
| 3 | 0.83 | n − 1 − 1.15i | 1 + 0.83(n−1) + 0.32i |
| 4 | 1 | n − 1 − 1.21i | n |

表中有限小数均按精确有理数处理。每轮开始前先依照长边的法向投影重排。对转动中的矩形，在起始法向上与尚未转动的上方矩形分离，在终止法向上与已经转好的下方矩形分离。两种投影界同时覆盖中间所有角度。最后将各竖条的左边排到 x = n−2−i，按编号递增逐根退出。

## 小规模证明结构

| 文件 | 证明内容 |
|---|---|
| [Bridge](Bridge.lean)、[Start](Start.lean) | 把点坐标放大一百万倍与整数证书比较。初始点集满足证书界，初始布局合法。 |
| [Single](Single.lean)、[Slide](Slide.lean)、[Turn](Turn.lean) | 将单块平移和直角旋转解释为原题的连续运动，检查墙壁、静止矩形和操作后的自动取走。 |
| [Spin](Spin.lean)、[RoundGeom](RoundGeom.lean) | 从整数比较推出安全圆和相对转角下的投影不等式。 |
| [Sweep](Sweep.lean)、[Batch](Batch.lean) | 按编号逐根转动，任意两根之间的相对转角始终至多一轮。将各轮展开并计算步数。 |
| [Sound](Sound.lean) | 解码指令，按列表归纳组合单步定理，推出整条序列满足原题。 |
| [Small](Small.lean) | 对 40 份证书逐例应用通用定理。 |

状态关系 `Fits` 要求每个仍占据的点都落在对应编号的证书矩形中。证书未列出的编号只能对应空集。每步结束后的自动取走只会缩小点集。平移指令删除一块时，证明其上边已到达或低于底边，因此整块与框的内部不交。最终证书列表为空即可推出原题的全部点集都为空。

## 独立运行整数检查器

在本目录使用 Lean 4.36.0 和 Python 3。整数检查器只依赖 Std。以下 PowerShell 命令生成 3 到 42 的全部证书，编译检查器，执行检查，并用内核复核三个小例子和两个反例。

```powershell
python generate.py
lean -o .lake/Cert.olean Cert.lean
$env:LEAN_PATH = (Resolve-Path .lake).Path
lean --run Run.lean
python samples.py
lean Samples.lean
```

单独生成任一规模的内核检查文件，例如最大规模。此步的内存消耗可达数 GB，建议逐个运行。

```powershell
python samples.py 42
lean -s 65536 .lake/Test42.lean
```

Spin.lean 另需 Mathlib 4.36.0，可在已有该依赖的 Lake 项目中执行
`lake env lean <Spin.lean 的绝对路径>`。

## 证书约定

采用逐根移出和安全圆收尾。为简化检查，所有规模共用此构造。圆内位置向内取整，坐标单位为百万分之一。共 40 例、29056 次单块操作，最大步数与 n 的比值为 69。

- g 给出矩形编号和目标左下角。沿直线平移。检查起终点包围盒的并集所张成的轴对齐包围盒。若穿过底边，整个横向范围须在缺口内。上边到达底边时删除。
- r 将顶行矩形绕 (1,n) 顺时针转 90°。起始矩形在转轴右下方，整段运动在顶墙下方，横坐标在 0 到 1 加条长之间。用转轴到各障碍物的最小距离与旋转半径比较，允许相切。
- s M 将剩余矩形绕框中心分 M 轮转 90°。每轮按编号递增逐根转 π/(2M)，按实际移动根数计步。检查每个角在安全圆内。在上方矩形的随动坐标系中，下面的矩形相对领先角在 0 与 π/(2M) 之间。用 Spin.lean 的高度上界检查间隙。全部转完后恢复轴对齐表示。

## 验证范围

Run.lean 执行整数检查器。Samples.lean 用 decide +kernel 证明指定输入的检查结果。Spin.lean 在实数上证明角度和投影高度界。两份反例分别压缩旋转轮数并同步调整步数、将目标位置越过左墙。

几何可靠性和原题结论由完整构建中的 Sound.lean、Small.lean 给出。单独运行 Run.lean 只能得到整数检查结果。

## 全量计时

在 Windows 上安装 Python 包 psutil 后，在本目录运行 `python -u benchmark.py`。脚本使用 elan 选定的 Lean，先编译 Cert.lean，再执行三次全量普通检查，最后按规模串行启动 40 个 Lean 进程，用 `decide +kernel` 核验每份证书。每例只接受 `propext`、`Classical.choice`、`Quot.sound` 这组公理依赖。生成的源文件和公理输出位于 .lake/TestN.lean 和 .lake/TestN.log。

[timings.csv](timings.csv) 中 run1 至 run3 为全量普通检查，数字行对应单例内核核验。时间为包含进程启动、导入和Lean 源文件的解析和类型检查 的墙钟秒数，不计 Python 生成、Cert.lean 预编译和进程间隔。内存按约 50 ms 间隔读取 Windows 进程峰值工作集，可能略低于退出瞬间的峰值。moves 是实际操作数，instructions 是证书指令数，整组分轮旋转仅占一条指令。
