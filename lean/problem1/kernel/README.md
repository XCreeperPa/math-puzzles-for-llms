# 第 1 题进阶的独立纯内核构建

**第 1 题 Lean 4 证明由 GPT 6.3 Astra 完成。** 2026-12-15 全量验证通过。基础定理 `problem1_basic` 和进阶唯一性定理 `problem1_advanced` 都只依赖 `propext`、`Classical.choice`、`Quot.sound`。见[公理审计](audit.txt)和[分层耗时](performance.md)。

## 环境与输入

使用 Windows、Python 3.12、elan 安装的 Lean 4.36.0 和已构建的 Mathlib 4.36.0。若尚未准备依赖，可在 `lean/problem1` 运行 `lake exe cache get`，再回到仓库根目录。脚本会查找本机的 `~/.elan/mathlib4-stable` 或项目的 `.lake/packages/mathlib`，也可用 `--mathlib` 指定 Mathlib 目录。

[证书目录](certificates/)包含实际验证使用的 13,792 份生成的 Lean 源文件和 6,507 份二进制输入。脚本按[清单](certificates/manifest.json)检查压缩包的 SHA-256、大小和文件数，再解包到独立构建目录。首次复现会重新编译证明，无需旧版原始数据或预编译的项目模块。

## 启动与恢复

全量构建仅由下面的命令启动。中断后重复同一命令即可继续。

```powershell
python -u -B lean/problem1/kernel/run.py full --jobs 6
```

按 Ctrl+C 停止。已完成模块的断点保存在 `.build/full/done`，重启时核对源码、二进制输入、依赖、工具链版本、编译结果和日志的 SHA-256 指纹。内存紧张时可以改用 `--jobs 3`，已有断点仍然有效。不要在运行时修改输入或工作目录。更换同版本 Mathlib 的本地构建后请用新构建目录。

查看已写入的断点数量，或单独跑 L2 到 L3 的小测试，可分别使用

```powershell
python -B lean/problem1/kernel/run.py status
python -B lean/problem1/kernel/run.py test --jobs 4
```

小测试使用独立的 `.build/test`。省略动作时默认小测试。`--stop-after 2` 在新编译两个模块后模拟中断，返回码为 130。每个模块的日志在对应生成源文件旁边。

## 验证范围

- `Rows.lean` 与 `Binding.lean` 检查完整的列索引、间隔、目标列严格递增和按行掩码包含关系。两端命中时先证明对应同一条记录，再把支撑线结论应用到整个区间。
- `Checked.lean` 从草稿提取并修复了几何、字节码、剪枝、覆盖及最终邻域的证明。`Glue.lean` 和 `Ends.lean` 给出配置与各层之间的衔接。
- [Global.lean](Global.lean) 用 L0 初始覆盖、10 次细化与 L10 终局证明得到 `Seven.global_cover`。`Planes.lean` 检验预计算值，`RowInput.lean` 仅把二进制数据展开成普通 Lean 项。
- 全量入口重编项目依赖及原有 [Problem1.lean](../Problem1.lean)，不导入常规 Lake 构建使用的 `Seven.Certificate`。运行成功应看到 `Verified full`，并可在 `.build/full/Problem1.log` 核对两条定理的公理。
- 附加的 `--regenerate` 选项供持有旧版 `Seven/Cert` 数据的开发者使用。它调用 `generate.py` 重新裁剪、预计算和分片。旧版数据未随本版发布，常规复现直接使用随附的分片。
