# 三维 Lennard–Jones 结晶研究

**本项目新增的三项成果 100% 由 AI（ChatGPT / OpenAI Codex）完成。** 数学推导、程序与证书、文稿及项目内复核均由 AI 完成。[YAY-YYY](https://github.com/YAY-YYY) 发起项目、提出研究目标并决定公开。引用的前人工作及第三方软件归原作者。AI 复算不等于独立同行评审。

**[2026 年 12 月 28 日 · 三项新成果与验证记录](results-20261228/README.md)**

| 研究问题 | 证明稿给出的结论 | 已验证和待验证的范围 |
|---|---|---|
| [任意空位](results-20261228/vacancies.md) | 指定母点集可任意选取有限子集，缺少合格邻域时有能量损失 | TL5 数值证书通过，空位与小扰动的解析推导待审 |
| [三接触插入](results-20261228/contact.md) | 保持原极小团不动，插入粒子并与至少三颗原粒子接触 | 数值证书通过，几何、路径与最短距证明待审 |
| [局部单向匹配](results-20261228/local.md) | 在精确极小样中，逐渐扩大的匹配区域足以推出能量相等 | 依赖第一项，解析推论待审，匹配区域的无条件存在性未证 |

*All three new research contributions were produced entirely by AI (ChatGPT / OpenAI Codex). Selected computational certificates were replayed. The new proofs await independent review and have not been formalized in Lean.*

## P9 固定版 · 2026 年 12 月 27 日

P9 的主要数学推导、形式化与写作由 ChatGPT（OpenAI Codex）完成。下方数值、证明包和检查记录均对应这一版。

[五篇短稿合订本](notes/LJ-20261227-P9.pdf) · [图解详稿](papers/) · [电子证明索引](papers/Proof-index.md) · [复验方法](notes/README.md#复验)

### 两个主要结果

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

### 证明与复核

- [五篇短稿](notes/) 还讨论四环标签错配、三角层远层估计和条件结晶。后两项依赖的假设见各篇说明。
- [双基元证明包](papers/Proofs/HCP-Lean-Source.zip) 和 [P9 稳定性证明包](papers/Proofs/LJ-Stability-P9.zip) 包含 Lean 源码、证明导读和数字证书。[TeX 源文件与插图](papers/Source/) 可用于核对详稿。
- 在仓库根目录运行 `python -X utf8 -B papers/run_checks.py` 可复算选定算术步骤。五个入口的 [Lean 核查记录](notes/Checks/Replay.txt) 包含 79 项公理依赖查询，其中含中间引理和同一定理的不同表述。

以上两项采用 2026 年 12 月 27 日 P9 固定版本，供独立检验与讨论。形式化检查只覆盖相应 Lean 声明，纸面推导与声明间的对应仍需审阅。此处标注 AI 的实际贡献，不代表 OpenAI 对研究结论的审定或背书。
