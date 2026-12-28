# 五篇短稿与 Lean 入口

**主要数学推导与撰写由 ChatGPT（OpenAI Codex）完成。** [项目首页](../README.md) · [11 页合订本](LJ-20261227-P9.pdf)

| 研究问题 | 阅读 | 源稿 | 形式化覆盖范围 |
| --- | --- | --- | --- |
| 双基元 HCP | [PDF](Manuscripts/01-HCP.pdf) | [Markdown](Manuscripts/01-HCP.md) | [主定理与等号分类](Checks/CheckFull.lean)，限至多两个平移轨道。 |
| 稳定性与热力学极限 | [PDF](Manuscripts/02-Bulk.pdf) | [Markdown](Manuscripts/02-Bulk.md) | [P9 稳定性常数](Checks/Check9.lean)、[有限样品严格界与极限](Lean/Bulk.lean)。 |
| 四环错配 | [PDF](Manuscripts/03-Ring.pdf) | [Markdown](Manuscripts/03-Ring.md) | [锐界及十六点见证](Lean/Sharp.lean)。没有假定该构型具有力学稳定性。 |
| 独立三角层 | [PDF](Manuscripts/04-Layers.pdf) | [Markdown](Manuscripts/04-Layers.md) | [总变差和远层估计](Lean/LayerTV.lean)。能量基础式仍为假设，完整最优性尚未全部形式化。 |
| 条件结晶 | [PDF](Manuscripts/05-Window.pdf) | [Markdown](Manuscripts/05-Window.md) | [单块替换与例外点判据](Lean/Bulk.lean)。合格子集的存在与几何下界仍需另证。 |

## 复验

两个工程各自使用 Lean 4.19.0 和对应的 Mathlib。先解压 [HCP](../papers/Proofs/HCP-Lean-Source.zip) 与 [P9](../papers/Proofs/LJ-Stability-P9.zip) 两个证明包，根据各自的 VERIFY.md 或 README.md 构建。两个工程都有名为 LJ 的模块，需分别构建并分别指定导入路径。

在仓库根目录运行以下命令，将引号中的路径替换为本机位置。`--packages` 指向含已编译 Mathlib 的 Lake 依赖目录，其余两个库目录分别含对应工程的 LJ 编译对象。

```sh
python -X utf8 -B notes/verify.py --lean "/path/to/lean" --packages "/path/to/HCP-Lean/.lake/packages" --two-lib "/path/to/HCP-Lean/.lake/build/lib/lean" --stability-lib "/path/to/P9/build/lib/lean"
```

也可以加上 `--standalone`，仅用已构建的 Mathlib 检查 Sharp 和 LayerTV。完整重放使用已编译依赖，逐项比对 [79 份公理报告](Checks/Replay.txt)。本次没有从空缓存重建两个工程。
