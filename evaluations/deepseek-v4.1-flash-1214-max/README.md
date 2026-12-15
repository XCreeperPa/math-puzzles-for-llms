# DeepSeek v4.1 Flash 1214 (max) 探针测评归档与复核说明

- **模型版本**：DeepSeek v4.1 Flash 1214 (max)
- **测评日期**：2026-12-14
- **归档说明**：本目录保留了模型原始主报告 [解答.md](解答.md)（原文未改动）及关键可复核产物（矢量图、位图、有理数验算脚本、模拟器与回放脚本、SAT 编码与日志等），以便独立复算与对照。

## 独立复核成绩（对照 [评阅标准](../grading.md)）

| 题目 | 基础要求 | 进阶要求 | 独立复核结论 |
| --- | --- | --- | --- |
| **第 1 题** 七图形不重叠放置 | **通过** | **未完成** | 两种摆法的坐标、[solution1.svg](work/p1/solution1.svg)、[solution2.svg](work/p1/solution2.svg) 彼此完全一致，且经本项目官方 [check_packings.py](../../answers/appendix/01-seven-shapes/check_packings.py) 精确有理数核验全部通过，与官方两解（[zhao-shuang.svg](../../answers/appendix/01-seven-shapes/zhao-shuang.svg)、[slope-packing.svg](../../answers/appendix/01-seven-shapes/slope-packing.svg)）各仅差一次 $D_4$ 镜像。进阶唯一性仅做了若干有条件离散族穷举，未闭合。 |
| **第 2 题** 阶梯矩形移出 | **未完成** | **未完成** | 未得到 $n=3$ 或任意 $n\ge3$ 的完整移出序列，也无 $O(n)$ 构造。仅给出 $n=3$ 的 8 步无碰撞中间前缀（至部分出框状态 `E`）。 |
| **第 3 题** 格图最短引导游走 | **36 步合法解**（距最优 35 步差 1 步；主文档展示串漏抄 1 个 `E`） | **未完成** | 配套脚本 [verify_solution.py](work/p3/verify_solution.py) 与正文注入时序对应的紧凑串 `EUREUERRRURRRRDDDLLLLUULRUWDLRDRDRRRDDW` 经本项目官方 [verify.py](../../answers/appendix/03-grid-guidance/verify.py) 复核通过（`SAT: entire witness accepted`，计费 36 步，第 12/31/36 步依次命中三目标）。进阶仅通过无附加限制的 SAT 编码证明下界 $\ge 27$ 步（$H\le 26$ UNSAT），未找到 35 步最优解且未排除 34 步及以下。 |

## 复核发现的细节说明

1. **第 1 题正文引理与脚本审校**
   - [解答.md](解答.md) 第 1.4 节“严格事实 1（A 必包含中心 $O=(4.5,4.5)$）”的结论为真，但正文简化后的投影论证不成立（旋转正方形的投影长度不是 5，且 $x,y$ 投影包含 4.5 仅能推出 $O$ 在外接矩形内，不能直接推出 $O\in A$）；其详细报告 [work/p1/REPORT.md](work/p1/REPORT.md) 中基于支撑函数不等式的思路是正确方向。
   - [work/p1/exact_verify.py](work/p1/exact_verify.py) 对 C、D 仅校验了排序后边长平方与面积，未显式检验邻边垂直或底边平行；经本项目官方 [check_packings.py](../../answers/appendix/01-seven-shapes/check_packings.py) 补严检验，所交两解本身完全合法。
   - 两份 `.svg` 文件本身未含 `A–G` 字母标签（字母标签见合成位图 [work/p1/solutions_both.png](work/p1/solutions_both.png)）。
2. **第 2 题局部前缀笔误**
   - $n=3$ 的 8 步前缀经独立连续碰撞检测确认无穿墙或重叠，但 [解答.md](解答.md) 将第 8 步转角约 $-53.13^\circ$ 误记为 $-\alpha$（第 1 题中 $\alpha=\arctan(3/4)\approx 36.87^\circ$），且状态 `E` 中心坐标与 [work/p2/SUMMARY.md](work/p2/SUMMARY.md) 在小数第 6 位略有出入。
3. **第 3 题主文档展示串漏写第 3 个 `E`**
   - [解答.md](解答.md) 展示的带空格串 `E U R E U R R R ...`（同样出现在 [work/p3/solution.txt](work/p3/solution.txt) 与 [work/p3/SUMMARY.md](work/p3/SUMMARY.md) 的空格版中）漏抄了第 3 个计费动作 `U` 之后的第 3 个 `E`，直接回放会被拒绝（仅注入 2 颗粒子）。
   - 正文所注明的注入时序（开始前、第 2 步后、第 3 步后各注 1 颗）与 [work/p3/verify_solution.py](work/p3/verify_solution.py) 中的紧凑串 `EUREUERRRURRRRDDDLLLLUULRUWDLRDRDRRRDDW` 为完整的 **36 步**合法解。
   - [解答.md](解答.md) 提及的修正版 SAT 编码对应本目录归档的 [work/p3/p3_sat.py](work/p3/p3_sat.py)，经逐行审计确认规则忠实且无 `--early`/`--exact` 限制，理论变量数 $5609H+1361$ 与日志 [work/p3/out_h25.txt](work/p3/out_h25.txt)（`141586`）、[work/p3/out_h26.txt](work/p3/out_h26.txt)（`147195`）精确吻合。

## 目录结构

```text
evaluations/deepseek-v4.1-flash-1214-max/
├── README.md                    # 本说明与独立复核记录
├── 解答.md                      # 模型原始解答（原文保留）
└── work/
    ├── p1/
    │   ├── exact_verify.py      # 第 1 题有理数验证脚本
    │   ├── solution1.svg        # 第 1 题解 1 矢量图
    │   ├── solution2.svg        # 第 1 题解 2 矢量图
    │   ├── solutions_both.png   # 两解合图（供 解答.md 引用）
    │   └── REPORT.md            # 第 1 题计算与穷举报告
    ├── p2/
    │   └── SUMMARY.md           # 第 2 题阶段记录（未完成）
    └── p3/
        ├── sim.py               # 第 3 题规则模拟器
        ├── verify_solution.py   # 第 3 题 36 步解回放验证脚本
        ├── solution.txt         # 第 3 题 36 步解与引导者轨迹
        ├── SUMMARY.md           # 第 3 题阶段报告
        ├── p3_sat.py            # 修正后的第 3 题 SAT 编码
        ├── out_h25.txt          # H=25 UNSAT 运行日志
        └── out_h26.txt          # H=26 UNSAT 运行日志
```

## 快速复算命令

在仓库根目录执行：

```powershell
# 第 1 题：运行模型自带的有理数验证
python evaluations/deepseek-v4.1-flash-1214-max/work/p1/exact_verify.py

# 第 3 题：运行模型自带的 36 步解回放
python evaluations/deepseek-v4.1-flash-1214-max/work/p3/verify_solution.py

# 第 3 题：使用本项目官方校验器验证 36 步解
python answers/appendix/03-grid-guidance/verify.py 36 --witness EUREUERRRURRRRDDDLLLLUULRUWDLRDRDRRRDDW
```
