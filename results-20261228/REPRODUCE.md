# 怎样复算这三份研究稿的数值部分

[成果与范围](README.md) · [核验程序](verify.py) · [SHA-256 清单](SHA256SUMS.txt)

两个 ZIP 都固定在 2026 年 12 月 28 日的版本。空位和局部判据共用一份。三接触包还包含最近一对粒子比较、谱估计及所需上游数据。下载仓库后在**仓库根目录**执行下面的命令，保留所有文件的原始换行。

## 第一步　核对文件

```shell
python -B results-20261228/verify.py
```

仅需 Python 标准库。程序核对本目录清单、两个固定 ZIP 的 SHA-256 和压缩包内各 11、37 项摘要。只完成这一步不能判断任何数学不等式是否成立。

## 第二步　选择计算

本次环境为 Windows、Python 3.11.15、GCC 15.1.0 和 python-flint 0.9.0。下面假设 `python` 指向所用的解释器。请保留 Python 断言，不要使用 `-O` 或 `-OO`。每次执行都解压到新的可写临时目录，退出后清理。程序只在本地运行。先审阅包内代码，再选择运行。

| 命令参数 | 所需环境 | 通过时的末行 | 对应日志 |
|---|---|---|---|
| `--run python` | Python 3.11 标准库，耗时较长 | `ALL 3 CLOSED INTERVALS PASSED` | [空位标准库](checks/tl.txt) |
| `--run fast` | Python 和支持有符号 128 位整数的 GCC C++17 | `TL1 FAST OK` | [空位加速版](checks/fast.txt) |
| `--run contact` | 同上，另需 python-flint 0.9.0 | `TC14 AND U32 REPLAY OK` | [三接触](checks/tc.txt) |

```shell
python -B results-20261228/verify.py --run python
python -B results-20261228/verify.py --run fast
python -B results-20261228/verify.py --run contact
```

也可以用 `--run all` 顺序执行全部计算。需要编译的两条路线要求能在 PATH 中找到 `g++`。如本地没有 python-flint，可在单独的 Python 环境中执行 `python -m pip install python-flint==0.9.0`。

## 第三步　核对检查范围

**空位包**　直接解压 [LJ-two-coset-vacancies-28.zip](packages/LJ-two-coset-vacancies-28.zip) 后，可在该目录运行 `python -B tl_check28.py` 或 `python -B tl_fast28.py`。两个程序使用相同的三组整数系数，有限实域采用不同的细分顺序和精度，谱与远场检查有共用代码。日志中的浮点近似便于对照，程序按整数或分数判定。

| 闭区间 | Python 有限实域节点 | C++ 有限实域节点 |
|---|---:|---:|
| 0.805 至 0.834 | 1,830,123 | 3,258,995 |
| 0.834 至 0.863 | 2,415,783 | 4,185,803 |
| 0.863 至 0.891 | 2,898,829 | 5,061,959 |

这两份日志支持 TL5 的数值部分。TL6、TL7、TL11、TL12 及 LT1、LT2 还需要阅读数学推导。**没有一条额外的程序命令可以直接验证局部单向匹配定理。**

**三接触包**　解压 [LJ-fixedN-contact-28.zip](packages/LJ-fixedN-contact-28.zip) 后可在该目录运行 `python -B replay.py`。输出来自以下四个入口。

| 包内入口 | 复查对象 |
|---|---|
| `e4/iso28replay.py` | 球权、谱、尺度与二维区域等上游数值条件 |
| `command/same33check.py` | 0.7832 初步分离的联合多项式和余量 |
| `command/tc_verify28.py` | 多项式符号、有限 FCC 比较、切口和尾项常数 |
| `command/sameu31check.py` | U31–U32 的符号及预算比较，涉及 0.7929 分离 |

末行包含 TC14，实际检查只覆盖支持这些推导的数值步骤。TC14 的连续路径论证、由数值条件到一般几何结论的推理仍待审阅。三份日志省略本机目录前缀。
