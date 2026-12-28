# 三维 Lennard–Jones 结晶研究

**主要数学推导由 ChatGPT（OpenAI Codex）完成。** 本项目由 [YAY-YYY](https://github.com/YAY-YYY) 发起并公开，研究者确定问题、组织研究路线并提出交叉核验要求。ChatGPT 在研究者指导下完成主要推导、候选构型分析、计算证书构造、Lean 形式化和文稿撰写。文献中的既有结果归原作者。

*Mathematical derivations, formalization and writing by ChatGPT (OpenAI Codex), under the direction of YAY-YYY. Research manuscripts in Chinese, with Lean 4 sources and reproducible checks.*

[五篇短稿合订本](notes/LJ-20261227-P9.pdf) · [图解详稿](papers/) · [电子证明索引](papers/Proof-index.md) · [复验方法](notes/README.md#复验)

## 两个主要结果

采用无截断势 $V(r)=r^{-12}-2r^{-6}$，对每个无序异点对计一次能量。记 $\mu$ 为所有三维非空有限点集的每粒子能量下确界，$e_*$ 为优化六方密堆积（HCP）的每粒子能量。

| 问题 | 本稿给出的结论 | 阅读路线 | 详稿 |
| --- | --- | --- | --- |
| 双基元周期点集中谁的能量最低？ | 在存在一个平移格使点集至多分成两个轨道的条件下，优化 HCP 是唯一极小构型，等号按欧氏等距分类。 | [3 页](papers/01-Route.pdf) | [54 页](papers/01-HCP.pdf) |
| 任意有限点集的单位能量能有多低？ | P9 版给出统一的稳定性界，并证明自由单位能量的热力学极限。 | [3 页](papers/02-Route.pdf) | [54 页](papers/02-Stability.pdf) |

两篇合起来得到

$$
-8.874620143434042 < \mu \le e_* \le -8.61107045935.
$$

**一般三维自由结晶问题仍未解决。** 要得到 $\mu=e_*$，还须证明反向不等式。周期点集的唯一性结论也不能直接推广到任意无限基态。

## 证明与复核

- [五篇短稿](notes/) 还讨论四环标签错配、三角层远层估计和条件结晶。后两项依赖的假设见各篇说明。
- [双基元证明包](papers/Proofs/HCP-Lean-Source.zip) 和 [P9 稳定性证明包](papers/Proofs/LJ-Stability-P9.zip) 包含 Lean 源码、证明导读和数字证书。[TeX 源文件与插图](papers/Source/) 可用于核对详稿。
- 在仓库根目录运行 `python -X utf8 -B papers/run_checks.py` 可复算选定算术步骤。五个入口的 [Lean 核查记录](notes/Checks/Replay.txt) 包含 79 项公理依赖查询，其中含中间引理和同一定理的不同表述。

本公开版采用 2026 年 12 月 27 日 P9 固定版本，供独立检验与讨论。形式化检查只覆盖相应 Lean 声明，纸面推导与声明间的对应仍需审阅。此处标注 AI 的实际贡献，不代表 OpenAI 对研究结论的审定或背书。
