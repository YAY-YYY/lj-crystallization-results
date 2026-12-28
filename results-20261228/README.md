# 三维 Lennard–Jones 结晶研究 · 2026 年 12 月 28 日

[仓库首页](../README.md) · [复算方法](REPRODUCE.md) · [文件摘要](SHA256SUMS.txt)

**本页三项新增研究成果 100% 由 AI（ChatGPT / OpenAI Codex）完成。** 项目内的数学推导、证明撰写、程序编制、数值证书构造、复算及本次整理均由 AI 执行。YAY-YYY 发起项目、提出研究目标并决定公开。引用的既有定理、文献、工具及软件库归各自作者。这里没有把项目内交叉复算列作外部同行评审，也不代表 OpenAI 认可这些结论。

*These three research contributions were produced 100% by AI (ChatGPT / OpenAI Codex). YAY-YYY initiated the project and released the materials. The numerical checks cover selected inequalities. The new mathematical arguments await independent review and have not been formally verified in Lean.*

## 读者可以先看什么？

| 问题与导读 | 计算部分已验证 | 待独立验证或尚未证明 |
|---|---|---|
| [01　任意空位与小扰动](vacancies.md) | TL5 的三档连续域不等式及相关正定性数值条件 | 从证书到任意占位、边界代价及最优阶的推导。小扰动另用板层估计 |
| [02　自由极小团的三接触插入](contact.md) | 初步分离、三接触和最短距离估计中列出的数值不等式 | 所有粒子数的几何论证、批量插入、外部路径及最短距结论 |
| [03　局部单向匹配](local.md) | 仅沿用 01 的上游数值证书，没有独立执行程序 | LT1–LT2 的解析推论待审。一般极小样中必有匹配区域仍未证明 |

这里的“已验证”指对固定输入运行随附程序并通过指定检查。检查记录可复现，程序实现和数学命题之间的对应也需要审阅。[P9 已形式化的双基元结果](../papers/Proof-index.md)是 01 和 03 的上游输入。**本次三篇没有任何一篇完成全文 Lean 验证。**

## 共同约定

研究三维自由空间中无截断的 12–6 势。长度以二聚体平衡距离为 1，势阱深度为 1。对非空有限异点集 $X$，每个无序对只计算一次。

$$
V(r)=r^{-12}-2r^{-6},\qquad E(X)=\sum_{\{x,y\}\subset X}V(|x-y|).
$$

$E_N^*$ 是固定 $N$ 的最低总能量，$\mu=\inf_{N\ge1}E_N^*/N$ 是自由体系的每粒子能量下确界，$h$ 是优化六方密堆积（HCP）的每粒子能量，对应 P9 的 $e_*$。

截取越来越大的 HCP 样品给出 $\mu\le h$。第一项限制母点集，第二项研究任意有限全局极小团的外侧结构，第三项给出推出等号的充分条件。**三项合在一起仍未证明一般情形的 $\mu=h$，也未证明所有无限基态唯一。**

## 原稿和代码

- [空位原稿](proofs/twosub28.md)与[局部判据原稿](proofs/two-local28.md)共用 [12:53 复算包](packages/LJ-two-coset-vacancies-28.zip)。[板层输入](proofs/slab.md)作为单独参考。
- [三接触原稿](proofs/third-contact28.md)、[初步分离](proofs/same28.md)、[两端比较](proofs/hjoint28.md)和[复核笔记](proofs/audit-same28.md)来自 [13:20 复算包](packages/LJ-fixedN-contact-28.zip)，本版截至 TC14 和 U32。
- 网页版保留原稿编号和推导顺序，调整数学公式与链接的显示方式。原始代码、整数数据、日志和包内文件摘要保留在两个 ZIP 中。各篇提到的后续目标不属于已验证结论。

欢迎通过仓库 Issues 指出问题。请尽量给出公式编号、相关假设、反例或复算命令和首个不一致的输出。
