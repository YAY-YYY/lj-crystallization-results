# 电子证明检索表

每项均从交付的 ZIP 中定位。行号以解压后文件第一行为 1，按文件内的声明名检索也可找到。对整文件引用只列文件名。

## 01-HCP

解压 HCP-Lean-Source.zip 后从 HCP-Lean/ 开始。工程有 522 个 .lean 文件，含查询和自动生成的源码。

### 主定理和点集量词

- CheckFull.lean
- LJ/TwoSite.lean 第 22 行，查找 two_site_hcp_explicit
- LJ/Crystal.lean

### 轴向参数

- LJ/AxialCert.lean 第 10 行，查找 outer80
- LJ/AxialNumbers.lean
- LJ/SharpTrial.lean

### 配位数与平移格

- LJ/Ball872.lean 第 13 行，查找 origin_value
- LJ/Coordination.lean
- LJ/Tight.lean
- LJ/Layers.lean

### 远层与层间配对

- LJ/ThetaEst.lean 第 35 行，查找 peak_upper
- LJ/Heat.lean 第 94 行，查找 improved
- LJ/LayerBound.lean 第 80 行，查找 valid_fine
- LJ/FarConvex.lean
- LJ/FarPair.lean
- LJ/Reduction.lean

### 面格余项和单盒估计

- LJ/PlaneTail.lean 第 37 行，查找 price_base
- LJ/Panel.lean 第 55 行，查找 rows
- LJ/Chord.lean
- LJ/Seven.lean 第 37 行，查找 diagonal_le
- LJ/ZoneProof.lean 第 33 行，查找 Inside.height_support

### 全域覆盖

- LJ/TreeCode.lean 第 62 行，查找 root
- LJ/ScreenProof.lean 第 26 行，查找 leaf_bound
- LJ/ScreenProof.lean 第 55 行，查找 Certified.sound
- LJ/Grid.lean 第 806 行，查找 region28

### 位移和刚性

- LJ/Rigid.lean 第 26 行，查找 D
- LJ/Strain.lean 第 43 行，查找 coarse
- LJ/Gram.lean 第 50 行，查找 dual_bound
- LJ/Displacement.lean 第 33 行，查找 controlled
- LJ/Bend.lean 第 29 行，查找 near_avg
- LJ/Loss.lean 第 18 行，查找 loss
- LJ/Variation.lean 第 59 行，查找 variation_point

### 矩阵比较和等号

- LJ/Round.lean
- LJ/Positivity.lean 第 15 行，查找 score_bound
- LJ/LossSum.lean 第 21 行，查找 loss_total
- LJ/Equality.lean
- LJ/Global.lean

### 精细包围

- LJ/FineValues.lean
- LJ/FineSlope.lean
- LJ/FineLocation.lean
- LJ/FineEnergy.lean
- LJ/Quantitative.lean

## 02-Stability

解压 LJ-Stability-P9.zip 后从 LJ-Stability-P9/ 开始。工程有 420 个 .lean 文件，含查询和自动生成的源码。

### 主定理与常数

- Check9.lean
- LJ/Price9/Result.lean 第 41 行，查找 unconditional_upper_bound_explicit
- LJ/Price9/Prices.lean 第 14 行，查找 price_exact

### 最小违反者

- LJ/SepMin.lean
- LJ/SepTrap.lean
- LJ/SepForce.lean
- LJ/SepShort.lean

### 两次短键排除

- LJ/SepPay.lean
- LJ/SepRows.lean 第 61 行，查找 valid_spec
- LJ/SepCertificate.lean 第 12 行，查找 table
- LJ/SepBudget.lean 第 34 行，查找 cost
- LJ/Tight/Pay.lean
- LJ/Tight/Certificate.lean 第 12 行，查找 table
- LJ/Tight/Final.lean

### 角核与测试圆

- LJ/Zonal.lean 第 24 行，查找 addition
- LJ/Zonal.lean 第 32 行，查找 zonal
- LJ/Double/Numbers.lean 第 11 行，查找 sepTest
- LJ/Double/Stair.lean 第 70 行，查找 envelopes_sound
- LJ/Double/Across.lean
- LJ/Price8/Accounts.lean

### 三角形比较

- LJ/Edge/Height.lean 第 47 行，查找 root_val
- LJ/Edge/Height.lean 第 52 行，查找 signed_val
- LJ/Edge/Arc.lean
- LJ/Q/Panel.lean
- LJ/C7/Complete.lean
- LJ/Double/Transport.lean

### 径向比较

- LJ/Price9/Atoms.lean
- LJ/IntegralKernel.lean
- LJ/Price9/Kernel.lean 第 300 行，查找 spectral
- LJ/Price9/Quintics.lean
- LJ/Price9/Radial.lean
- LJ/Price9/Join.lean 第 56 行，查找 assemble

### 去掉分离假设

- LJ/Smaller/Combine.lean
- LJ/Price9/Bound.lean
- LJ/Price9/Result.lean 第 50 行，查找 energy_density_lower_bound

### 极限与单块替换

- Bulk.lean 第 92 行，查找 strict_finite
- Bulk.lean 第 150 行，查找 finite_limit
- Bulk.lean 第 186 行，查找 replace_patch
- Bulk.lean 第 200 行，查找 local_crystallization
