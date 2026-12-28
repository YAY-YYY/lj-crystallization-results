import LJ.Step

namespace LJ.Exact
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem loc6668_300_0 : total 0 (slab 28 10000 6668 3 0 0) = 0 := rfl
private theorem loc6668_300_s0 : slab 28 10000 6668 3 0 0 0 = 230415467 := by decide +kernel
private theorem loc6668_300_1 : total 1 (slab 28 10000 6668 3 0 0) = 230415467 :=
  total_step loc6668_300_0 loc6668_300_s0
private theorem loc6668_300_s1 : slab 28 10000 6668 3 0 0 1 = 271808979 := by decide +kernel
private theorem loc6668_300_2 : total 2 (slab 28 10000 6668 3 0 0) = 502224446 :=
  total_step loc6668_300_1 loc6668_300_s1
private theorem loc6668_300_s2 : slab 28 10000 6668 3 0 0 2 = 322097548 := by decide +kernel
private theorem loc6668_300_3 : total 3 (slab 28 10000 6668 3 0 0) = 824321994 :=
  total_step loc6668_300_2 loc6668_300_s2
private theorem loc6668_300_s3 : slab 28 10000 6668 3 0 0 3 = 383563616 := by decide +kernel
private theorem loc6668_300_4 : total 4 (slab 28 10000 6668 3 0 0) = 1207885610 :=
  total_step loc6668_300_3 loc6668_300_s3
private theorem loc6668_300_s4 : slab 28 10000 6668 3 0 0 4 = 459191407 := by decide +kernel
private theorem loc6668_300_5 : total 5 (slab 28 10000 6668 3 0 0) = 1667077017 :=
  total_step loc6668_300_4 loc6668_300_s4
private theorem loc6668_300_s5 : slab 28 10000 6668 3 0 0 5 = 552926136 := by decide +kernel
private theorem loc6668_300_6 : total 6 (slab 28 10000 6668 3 0 0) = 2220003153 :=
  total_step loc6668_300_5 loc6668_300_s5
private theorem loc6668_300_s6 : slab 28 10000 6668 3 0 0 6 = 670045599 := by decide +kernel
private theorem loc6668_300_7 : total 7 (slab 28 10000 6668 3 0 0) = 2890048752 :=
  total_step loc6668_300_6 loc6668_300_s6
private theorem loc6668_300_s7 : slab 28 10000 6668 3 0 0 7 = 817703895 := by decide +kernel
private theorem loc6668_300_8 : total 8 (slab 28 10000 6668 3 0 0) = 3707752647 :=
  total_step loc6668_300_7 loc6668_300_s7
private theorem loc6668_300_s8 : slab 28 10000 6668 3 0 0 8 = 1005736026 := by decide +kernel
private theorem loc6668_300_9 : total 9 (slab 28 10000 6668 3 0 0) = 4713488673 :=
  total_step loc6668_300_8 loc6668_300_s8
private theorem loc6668_300_s9 : slab 28 10000 6668 3 0 0 9 = 1247877220 := by decide +kernel
private theorem loc6668_300_10 : total 10 (slab 28 10000 6668 3 0 0) = 5961365893 :=
  total_step loc6668_300_9 loc6668_300_s9
private theorem loc6668_300_s10 : slab 28 10000 6668 3 0 0 10 = 1563640615 := by decide +kernel
private theorem loc6668_300_11 : total 11 (slab 28 10000 6668 3 0 0) = 7525006508 :=
  total_step loc6668_300_10 loc6668_300_s10
private theorem loc6668_300_s11 : slab 28 10000 6668 3 0 0 11 = 1981278493 := by decide +kernel
private theorem loc6668_300_12 : total 12 (slab 28 10000 6668 3 0 0) = 9506285001 :=
  total_step loc6668_300_11 loc6668_300_s11
private theorem loc6668_300_s12 : slab 28 10000 6668 3 0 0 12 = 2542565999 := by decide +kernel
private theorem loc6668_300_13 : total 13 (slab 28 10000 6668 3 0 0) = 12048851000 :=
  total_step loc6668_300_12 loc6668_300_s12
private theorem loc6668_300_s13 : slab 28 10000 6668 3 0 0 13 = 3310740793 := by decide +kernel
private theorem loc6668_300_14 : total 14 (slab 28 10000 6668 3 0 0) = 15359591793 :=
  total_step loc6668_300_13 loc6668_300_s13
private theorem loc6668_300_s14 : slab 28 10000 6668 3 0 0 14 = 4384094544 := by decide +kernel
private theorem loc6668_300_15 : total 15 (slab 28 10000 6668 3 0 0) = 19743686337 :=
  total_step loc6668_300_14 loc6668_300_s14
private theorem loc6668_300_s15 : slab 28 10000 6668 3 0 0 15 = 5920056381 := by decide +kernel
private theorem loc6668_300_16 : total 16 (slab 28 10000 6668 3 0 0) = 25663742718 :=
  total_step loc6668_300_15 loc6668_300_s15
private theorem loc6668_300_s16 : slab 28 10000 6668 3 0 0 16 = 8179592465 := by decide +kernel
private theorem loc6668_300_17 : total 17 (slab 28 10000 6668 3 0 0) = 33843335183 :=
  total_step loc6668_300_16 loc6668_300_s16
private theorem loc6668_300_s17 : slab 28 10000 6668 3 0 0 17 = 11612878881 := by decide +kernel
private theorem loc6668_300_18 : total 18 (slab 28 10000 6668 3 0 0) = 45456214064 :=
  total_step loc6668_300_17 loc6668_300_s17
private theorem loc6668_300_s18 : slab 28 10000 6668 3 0 0 18 = 17033640396 := by decide +kernel
private theorem loc6668_300_19 : total 19 (slab 28 10000 6668 3 0 0) = 62489854460 :=
  total_step loc6668_300_18 loc6668_300_s18
private theorem loc6668_300_s19 : slab 28 10000 6668 3 0 0 19 = 25996908097 := by decide +kernel
private theorem loc6668_300_20 : total 20 (slab 28 10000 6668 3 0 0) = 88486762557 :=
  total_step loc6668_300_19 loc6668_300_s19
private theorem loc6668_300_s20 : slab 28 10000 6668 3 0 0 20 = 41681665880 := by decide +kernel
private theorem loc6668_300_21 : total 21 (slab 28 10000 6668 3 0 0) = 130168428437 :=
  total_step loc6668_300_20 loc6668_300_s20
private theorem loc6668_300_s21 : slab 28 10000 6668 3 0 0 21 = 71152929105 := by decide +kernel
private theorem loc6668_300_22 : total 22 (slab 28 10000 6668 3 0 0) = 201321357542 :=
  total_step loc6668_300_21 loc6668_300_s21
private theorem loc6668_300_s22 : slab 28 10000 6668 3 0 0 22 = 131874134911 := by decide +kernel
private theorem loc6668_300_23 : total 23 (slab 28 10000 6668 3 0 0) = 333195492453 :=
  total_step loc6668_300_22 loc6668_300_s22
private theorem loc6668_300_s23 : slab 28 10000 6668 3 0 0 23 = 273523221554 := by decide +kernel
private theorem loc6668_300_24 : total 24 (slab 28 10000 6668 3 0 0) = 606718714007 :=
  total_step loc6668_300_23 loc6668_300_s23
private theorem loc6668_300_s24 : slab 28 10000 6668 3 0 0 24 = 667943006251 := by decide +kernel
private theorem loc6668_300_25 : total 25 (slab 28 10000 6668 3 0 0) = 1274661720258 :=
  total_step loc6668_300_24 loc6668_300_s24
private theorem loc6668_300_s25 : slab 28 10000 6668 3 0 0 25 = 2115462396522 := by decide +kernel
private theorem loc6668_300_26 : total 26 (slab 28 10000 6668 3 0 0) = 3390124116780 :=
  total_step loc6668_300_25 loc6668_300_s25
private theorem loc6668_300_s26 : slab 28 10000 6668 3 0 0 26 = 11084775782605 := by decide +kernel
private theorem loc6668_300_27 : total 27 (slab 28 10000 6668 3 0 0) = 14474899899385 :=
  total_step loc6668_300_26 loc6668_300_s26
private theorem loc6668_300_s27 : slab 28 10000 6668 3 0 0 27 = 219661104633576 := by decide +kernel
private theorem loc6668_300_28 : total 28 (slab 28 10000 6668 3 0 0) = 234136004532961 :=
  total_step loc6668_300_27 loc6668_300_s27
private theorem loc6668_300_s28 : slab 28 10000 6668 3 0 0 28 = 224563391412112 := by decide +kernel
private theorem loc6668_300_29 : total 29 (slab 28 10000 6668 3 0 0) = 458699395945073 :=
  total_step loc6668_300_28 loc6668_300_s28
private theorem loc6668_300_s29 : slab 28 10000 6668 3 0 0 29 = 219661104633576 := by decide +kernel
private theorem loc6668_300_30 : total 30 (slab 28 10000 6668 3 0 0) = 678360500578649 :=
  total_step loc6668_300_29 loc6668_300_s29
private theorem loc6668_300_s30 : slab 28 10000 6668 3 0 0 30 = 11084775782605 := by decide +kernel
private theorem loc6668_300_31 : total 31 (slab 28 10000 6668 3 0 0) = 689445276361254 :=
  total_step loc6668_300_30 loc6668_300_s30
private theorem loc6668_300_s31 : slab 28 10000 6668 3 0 0 31 = 2115462396522 := by decide +kernel
private theorem loc6668_300_32 : total 32 (slab 28 10000 6668 3 0 0) = 691560738757776 :=
  total_step loc6668_300_31 loc6668_300_s31
private theorem loc6668_300_s32 : slab 28 10000 6668 3 0 0 32 = 667943006251 := by decide +kernel
private theorem loc6668_300_33 : total 33 (slab 28 10000 6668 3 0 0) = 692228681764027 :=
  total_step loc6668_300_32 loc6668_300_s32
private theorem loc6668_300_s33 : slab 28 10000 6668 3 0 0 33 = 273523221554 := by decide +kernel
private theorem loc6668_300_34 : total 34 (slab 28 10000 6668 3 0 0) = 692502204985581 :=
  total_step loc6668_300_33 loc6668_300_s33
private theorem loc6668_300_s34 : slab 28 10000 6668 3 0 0 34 = 131874134911 := by decide +kernel
private theorem loc6668_300_35 : total 35 (slab 28 10000 6668 3 0 0) = 692634079120492 :=
  total_step loc6668_300_34 loc6668_300_s34
private theorem loc6668_300_s35 : slab 28 10000 6668 3 0 0 35 = 71152929105 := by decide +kernel
private theorem loc6668_300_36 : total 36 (slab 28 10000 6668 3 0 0) = 692705232049597 :=
  total_step loc6668_300_35 loc6668_300_s35
private theorem loc6668_300_s36 : slab 28 10000 6668 3 0 0 36 = 41681665880 := by decide +kernel
private theorem loc6668_300_37 : total 37 (slab 28 10000 6668 3 0 0) = 692746913715477 :=
  total_step loc6668_300_36 loc6668_300_s36
private theorem loc6668_300_s37 : slab 28 10000 6668 3 0 0 37 = 25996908097 := by decide +kernel
private theorem loc6668_300_38 : total 38 (slab 28 10000 6668 3 0 0) = 692772910623574 :=
  total_step loc6668_300_37 loc6668_300_s37
private theorem loc6668_300_s38 : slab 28 10000 6668 3 0 0 38 = 17033640396 := by decide +kernel
private theorem loc6668_300_39 : total 39 (slab 28 10000 6668 3 0 0) = 692789944263970 :=
  total_step loc6668_300_38 loc6668_300_s38
private theorem loc6668_300_s39 : slab 28 10000 6668 3 0 0 39 = 11612878881 := by decide +kernel
private theorem loc6668_300_40 : total 40 (slab 28 10000 6668 3 0 0) = 692801557142851 :=
  total_step loc6668_300_39 loc6668_300_s39
private theorem loc6668_300_s40 : slab 28 10000 6668 3 0 0 40 = 8179592465 := by decide +kernel
private theorem loc6668_300_41 : total 41 (slab 28 10000 6668 3 0 0) = 692809736735316 :=
  total_step loc6668_300_40 loc6668_300_s40
private theorem loc6668_300_s41 : slab 28 10000 6668 3 0 0 41 = 5920056381 := by decide +kernel
private theorem loc6668_300_42 : total 42 (slab 28 10000 6668 3 0 0) = 692815656791697 :=
  total_step loc6668_300_41 loc6668_300_s41
private theorem loc6668_300_s42 : slab 28 10000 6668 3 0 0 42 = 4384094544 := by decide +kernel
private theorem loc6668_300_43 : total 43 (slab 28 10000 6668 3 0 0) = 692820040886241 :=
  total_step loc6668_300_42 loc6668_300_s42
private theorem loc6668_300_s43 : slab 28 10000 6668 3 0 0 43 = 3310740793 := by decide +kernel
private theorem loc6668_300_44 : total 44 (slab 28 10000 6668 3 0 0) = 692823351627034 :=
  total_step loc6668_300_43 loc6668_300_s43
private theorem loc6668_300_s44 : slab 28 10000 6668 3 0 0 44 = 2542565999 := by decide +kernel
private theorem loc6668_300_45 : total 45 (slab 28 10000 6668 3 0 0) = 692825894193033 :=
  total_step loc6668_300_44 loc6668_300_s44
private theorem loc6668_300_s45 : slab 28 10000 6668 3 0 0 45 = 1981278493 := by decide +kernel
private theorem loc6668_300_46 : total 46 (slab 28 10000 6668 3 0 0) = 692827875471526 :=
  total_step loc6668_300_45 loc6668_300_s45
private theorem loc6668_300_s46 : slab 28 10000 6668 3 0 0 46 = 1563640615 := by decide +kernel
private theorem loc6668_300_47 : total 47 (slab 28 10000 6668 3 0 0) = 692829439112141 :=
  total_step loc6668_300_46 loc6668_300_s46
private theorem loc6668_300_s47 : slab 28 10000 6668 3 0 0 47 = 1247877220 := by decide +kernel
private theorem loc6668_300_48 : total 48 (slab 28 10000 6668 3 0 0) = 692830686989361 :=
  total_step loc6668_300_47 loc6668_300_s47
private theorem loc6668_300_s48 : slab 28 10000 6668 3 0 0 48 = 1005736026 := by decide +kernel
private theorem loc6668_300_49 : total 49 (slab 28 10000 6668 3 0 0) = 692831692725387 :=
  total_step loc6668_300_48 loc6668_300_s48
private theorem loc6668_300_s49 : slab 28 10000 6668 3 0 0 49 = 817703895 := by decide +kernel
private theorem loc6668_300_50 : total 50 (slab 28 10000 6668 3 0 0) = 692832510429282 :=
  total_step loc6668_300_49 loc6668_300_s49
private theorem loc6668_300_s50 : slab 28 10000 6668 3 0 0 50 = 670045599 := by decide +kernel
private theorem loc6668_300_51 : total 51 (slab 28 10000 6668 3 0 0) = 692833180474881 :=
  total_step loc6668_300_50 loc6668_300_s50
private theorem loc6668_300_s51 : slab 28 10000 6668 3 0 0 51 = 552926136 := by decide +kernel
private theorem loc6668_300_52 : total 52 (slab 28 10000 6668 3 0 0) = 692833733401017 :=
  total_step loc6668_300_51 loc6668_300_s51
private theorem loc6668_300_s52 : slab 28 10000 6668 3 0 0 52 = 459191407 := by decide +kernel
private theorem loc6668_300_53 : total 53 (slab 28 10000 6668 3 0 0) = 692834192592424 :=
  total_step loc6668_300_52 loc6668_300_s52
private theorem loc6668_300_s53 : slab 28 10000 6668 3 0 0 53 = 383563616 := by decide +kernel
private theorem loc6668_300_54 : total 54 (slab 28 10000 6668 3 0 0) = 692834576156040 :=
  total_step loc6668_300_53 loc6668_300_s53
private theorem loc6668_300_s54 : slab 28 10000 6668 3 0 0 54 = 322097548 := by decide +kernel
private theorem loc6668_300_55 : total 55 (slab 28 10000 6668 3 0 0) = 692834898253588 :=
  total_step loc6668_300_54 loc6668_300_s54
private theorem loc6668_300_s55 : slab 28 10000 6668 3 0 0 55 = 271808979 := by decide +kernel
private theorem loc6668_300_56 : total 56 (slab 28 10000 6668 3 0 0) = 692835170062567 :=
  total_step loc6668_300_55 loc6668_300_s55
private theorem loc6668_300_s56 : slab 28 10000 6668 3 0 0 56 = 230415467 := by decide +kernel
private theorem loc6668_300_57 : total 57 (slab 28 10000 6668 3 0 0) = 692835400478034 :=
  total_step loc6668_300_56 loc6668_300_s56
private theorem loc6668_300_part : part 28 10000 6668 3 0 0 = 692835400478034 := loc6668_300_57
private theorem loc6668_301_0 : total 0 (slab 28 10000 6668 3 0 1) = 0 := rfl
private theorem loc6668_301_s0 : slab 28 10000 6668 3 0 1 0 = 244587035 := by decide +kernel
private theorem loc6668_301_1 : total 1 (slab 28 10000 6668 3 0 1) = 244587035 :=
  total_step loc6668_301_0 loc6668_301_s0
private theorem loc6668_301_s1 : slab 28 10000 6668 3 0 1 1 = 288833986 := by decide +kernel
private theorem loc6668_301_2 : total 2 (slab 28 10000 6668 3 0 1) = 533421021 :=
  total_step loc6668_301_1 loc6668_301_s1
private theorem loc6668_301_s2 : slab 28 10000 6668 3 0 1 2 = 342674032 := by decide +kernel
private theorem loc6668_301_3 : total 3 (slab 28 10000 6668 3 0 1) = 876095053 :=
  total_step loc6668_301_2 loc6668_301_s2
private theorem loc6668_301_s3 : slab 28 10000 6668 3 0 1 3 = 408598541 := by decide +kernel
private theorem loc6668_301_4 : total 4 (slab 28 10000 6668 3 0 1) = 1284693594 :=
  total_step loc6668_301_3 loc6668_301_s3
private theorem loc6668_301_s4 : slab 28 10000 6668 3 0 1 4 = 489876789 := by decide +kernel
private theorem loc6668_301_5 : total 5 (slab 28 10000 6668 3 0 1) = 1774570383 :=
  total_step loc6668_301_4 loc6668_301_s4
private theorem loc6668_301_s5 : slab 28 10000 6668 3 0 1 5 = 590847485 := by decide +kernel
private theorem loc6668_301_6 : total 6 (slab 28 10000 6668 3 0 1) = 2365417868 :=
  total_step loc6668_301_5 loc6668_301_s5
private theorem loc6668_301_s6 : slab 28 10000 6668 3 0 1 6 = 717340459 := by decide +kernel
private theorem loc6668_301_7 : total 7 (slab 28 10000 6668 3 0 1) = 3082758327 :=
  total_step loc6668_301_6 loc6668_301_s6
private theorem loc6668_301_s7 : slab 28 10000 6668 3 0 1 7 = 877294463 := by decide +kernel
private theorem loc6668_301_8 : total 8 (slab 28 10000 6668 3 0 1) = 3960052790 :=
  total_step loc6668_301_7 loc6668_301_s7
private theorem loc6668_301_s8 : slab 28 10000 6668 3 0 1 8 = 1081680178 := by decide +kernel
private theorem loc6668_301_9 : total 9 (slab 28 10000 6668 3 0 1) = 5041732968 :=
  total_step loc6668_301_8 loc6668_301_s8
private theorem loc6668_301_s9 : slab 28 10000 6668 3 0 1 9 = 1345904577 := by decide +kernel
private theorem loc6668_301_10 : total 10 (slab 28 10000 6668 3 0 1) = 6387637545 :=
  total_step loc6668_301_9 loc6668_301_s9
private theorem loc6668_301_s10 : slab 28 10000 6668 3 0 1 10 = 1691991540 := by decide +kernel
private theorem loc6668_301_11 : total 11 (slab 28 10000 6668 3 0 1) = 8079629085 :=
  total_step loc6668_301_10 loc6668_301_s10
private theorem loc6668_301_s11 : slab 28 10000 6668 3 0 1 11 = 2152046320 := by decide +kernel
private theorem loc6668_301_12 : total 12 (slab 28 10000 6668 3 0 1) = 10231675405 :=
  total_step loc6668_301_11 loc6668_301_s11
private theorem loc6668_301_s12 : slab 28 10000 6668 3 0 1 12 = 2773901975 := by decide +kernel
private theorem loc6668_301_13 : total 13 (slab 28 10000 6668 3 0 1) = 13005577380 :=
  total_step loc6668_301_12 loc6668_301_s12
private theorem loc6668_301_s13 : slab 28 10000 6668 3 0 1 13 = 3630582836 := by decide +kernel
private theorem loc6668_301_14 : total 14 (slab 28 10000 6668 3 0 1) = 16636160216 :=
  total_step loc6668_301_13 loc6668_301_s13
private theorem loc6668_301_s14 : slab 28 10000 6668 3 0 1 14 = 4836684988 := by decide +kernel
private theorem loc6668_301_15 : total 15 (slab 28 10000 6668 3 0 1) = 21472845204 :=
  total_step loc6668_301_14 loc6668_301_s14
private theorem loc6668_301_s15 : slab 28 10000 6668 3 0 1 15 = 6577769030 := by decide +kernel
private theorem loc6668_301_16 : total 16 (slab 28 10000 6668 3 0 1) = 28050614234 :=
  total_step loc6668_301_15 loc6668_301_s15
private theorem loc6668_301_s16 : slab 28 10000 6668 3 0 1 16 = 9165337972 := by decide +kernel
private theorem loc6668_301_17 : total 17 (slab 28 10000 6668 3 0 1) = 37215952206 :=
  total_step loc6668_301_16 loc6668_301_s16
private theorem loc6668_301_s17 : slab 28 10000 6668 3 0 1 17 = 13144717774 := by decide +kernel
private theorem loc6668_301_18 : total 18 (slab 28 10000 6668 3 0 1) = 50360669980 :=
  total_step loc6668_301_17 loc6668_301_s17
private theorem loc6668_301_s18 : slab 28 10000 6668 3 0 1 18 = 19518962563 := by decide +kernel
private theorem loc6668_301_19 : total 19 (slab 28 10000 6668 3 0 1) = 69879632543 :=
  total_step loc6668_301_18 loc6668_301_s18
private theorem loc6668_301_s19 : slab 28 10000 6668 3 0 1 19 = 30245576722 := by decide +kernel
private theorem loc6668_301_20 : total 20 (slab 28 10000 6668 3 0 1) = 100125209265 :=
  total_step loc6668_301_19 loc6668_301_s19
private theorem loc6668_301_s20 : slab 28 10000 6668 3 0 1 20 = 49430857799 := by decide +kernel
private theorem loc6668_301_21 : total 21 (slab 28 10000 6668 3 0 1) = 149556067064 :=
  total_step loc6668_301_20 loc6668_301_s20
private theorem loc6668_301_s21 : slab 28 10000 6668 3 0 1 21 = 86501980111 := by decide +kernel
private theorem loc6668_301_22 : total 22 (slab 28 10000 6668 3 0 1) = 236058047175 :=
  total_step loc6668_301_21 loc6668_301_s21
private theorem loc6668_301_s22 : slab 28 10000 6668 3 0 1 22 = 165767360533 := by decide +kernel
private theorem loc6668_301_23 : total 23 (slab 28 10000 6668 3 0 1) = 401825407708 :=
  total_step loc6668_301_22 loc6668_301_s22
private theorem loc6668_301_s23 : slab 28 10000 6668 3 0 1 23 = 360464920958 := by decide +kernel
private theorem loc6668_301_24 : total 24 (slab 28 10000 6668 3 0 1) = 762290328666 :=
  total_step loc6668_301_23 loc6668_301_s23
private theorem loc6668_301_s24 : slab 28 10000 6668 3 0 1 24 = 945633598740 := by decide +kernel
private theorem loc6668_301_25 : total 25 (slab 28 10000 6668 3 0 1) = 1707923927406 :=
  total_step loc6668_301_24 loc6668_301_s24
private theorem loc6668_301_s25 : slab 28 10000 6668 3 0 1 25 = 3362461595790 := by decide +kernel
private theorem loc6668_301_26 : total 26 (slab 28 10000 6668 3 0 1) = 5070385523196 :=
  total_step loc6668_301_25 loc6668_301_s25
private theorem loc6668_301_s26 : slab 28 10000 6668 3 0 1 26 = 20205372583813 := by decide +kernel
private theorem loc6668_301_27 : total 27 (slab 28 10000 6668 3 0 1) = 25275758107009 :=
  total_step loc6668_301_26 loc6668_301_s26
private theorem loc6668_301_s27 : slab 28 10000 6668 3 0 1 27 = 256215154477458 := by decide +kernel
private theorem loc6668_301_28 : total 28 (slab 28 10000 6668 3 0 1) = 281490912584467 :=
  total_step loc6668_301_27 loc6668_301_s27
private theorem loc6668_301_s28 : slab 28 10000 6668 3 0 1 28 = 418909438706947 := by decide +kernel
private theorem loc6668_301_29 : total 29 (slab 28 10000 6668 3 0 1) = 700400351291414 :=
  total_step loc6668_301_28 loc6668_301_s28
private theorem loc6668_301_s29 : slab 28 10000 6668 3 0 1 29 = 43903790067091 := by decide +kernel
private theorem loc6668_301_30 : total 30 (slab 28 10000 6668 3 0 1) = 744304141358505 :=
  total_step loc6668_301_29 loc6668_301_s29
private theorem loc6668_301_s30 : slab 28 10000 6668 3 0 1 30 = 5685053369322 := by decide +kernel
private theorem loc6668_301_31 : total 31 (slab 28 10000 6668 3 0 1) = 749989194727827 :=
  total_step loc6668_301_30 loc6668_301_s30
private theorem loc6668_301_s31 : slab 28 10000 6668 3 0 1 31 = 1383821534255 := by decide +kernel
private theorem loc6668_301_32 : total 32 (slab 28 10000 6668 3 0 1) = 751373016262082 :=
  total_step loc6668_301_31 loc6668_301_s31
private theorem loc6668_301_s32 : slab 28 10000 6668 3 0 1 32 = 484849890752 := by decide +kernel
private theorem loc6668_301_33 : total 33 (slab 28 10000 6668 3 0 1) = 751857866152834 :=
  total_step loc6668_301_32 loc6668_301_s32
private theorem loc6668_301_s33 : slab 28 10000 6668 3 0 1 33 = 211273098699 := by decide +kernel
private theorem loc6668_301_34 : total 34 (slab 28 10000 6668 3 0 1) = 752069139251533 :=
  total_step loc6668_301_33 loc6668_301_s33
private theorem loc6668_301_s34 : slab 28 10000 6668 3 0 1 34 = 106213231450 := by decide +kernel
private theorem loc6668_301_35 : total 35 (slab 28 10000 6668 3 0 1) = 752175352482983 :=
  total_step loc6668_301_34 loc6668_301_s34
private theorem loc6668_301_s35 : slab 28 10000 6668 3 0 1 35 = 59059068284 := by decide +kernel
private theorem loc6668_301_36 : total 36 (slab 28 10000 6668 3 0 1) = 752234411551267 :=
  total_step loc6668_301_35 loc6668_301_s35
private theorem loc6668_301_s36 : slab 28 10000 6668 3 0 1 36 = 35390498479 := by decide +kernel
private theorem loc6668_301_37 : total 37 (slab 28 10000 6668 3 0 1) = 752269802049746 :=
  total_step loc6668_301_36 loc6668_301_s36
private theorem loc6668_301_s37 : slab 28 10000 6668 3 0 1 37 = 22466374400 := by decide +kernel
private theorem loc6668_301_38 : total 38 (slab 28 10000 6668 3 0 1) = 752292268424146 :=
  total_step loc6668_301_37 loc6668_301_s37
private theorem loc6668_301_s38 : slab 28 10000 6668 3 0 1 38 = 14929490533 := by decide +kernel
private theorem loc6668_301_39 : total 39 (slab 28 10000 6668 3 0 1) = 752307197914679 :=
  total_step loc6668_301_38 loc6668_301_s38
private theorem loc6668_301_s39 : slab 28 10000 6668 3 0 1 39 = 10295950539 := by decide +kernel
private theorem loc6668_301_40 : total 40 (slab 28 10000 6668 3 0 1) = 752317493865218 :=
  total_step loc6668_301_39 loc6668_301_s39
private theorem loc6668_301_s40 : slab 28 10000 6668 3 0 1 40 = 7321198505 := by decide +kernel
private theorem loc6668_301_41 : total 41 (slab 28 10000 6668 3 0 1) = 752324815063723 :=
  total_step loc6668_301_40 loc6668_301_s40
private theorem loc6668_301_s41 : slab 28 10000 6668 3 0 1 41 = 5341024061 := by decide +kernel
private theorem loc6668_301_42 : total 42 (slab 28 10000 6668 3 0 1) = 752330156087784 :=
  total_step loc6668_301_41 loc6668_301_s41
private theorem loc6668_301_s42 : slab 28 10000 6668 3 0 1 42 = 3981870152 := by decide +kernel
private theorem loc6668_301_43 : total 43 (slab 28 10000 6668 3 0 1) = 752334137957936 :=
  total_step loc6668_301_42 loc6668_301_s42
private theorem loc6668_301_s43 : slab 28 10000 6668 3 0 1 43 = 3024141086 := by decide +kernel
private theorem loc6668_301_44 : total 44 (slab 28 10000 6668 3 0 1) = 752337162099022 :=
  total_step loc6668_301_43 loc6668_301_s43
private theorem loc6668_301_s44 : slab 28 10000 6668 3 0 1 44 = 2333763882 := by decide +kernel
private theorem loc6668_301_45 : total 45 (slab 28 10000 6668 3 0 1) = 752339495862904 :=
  total_step loc6668_301_44 loc6668_301_s44
private theorem loc6668_301_s45 : slab 28 10000 6668 3 0 1 45 = 1826149611 := by decide +kernel
private theorem loc6668_301_46 : total 46 (slab 28 10000 6668 3 0 1) = 752341322012515 :=
  total_step loc6668_301_45 loc6668_301_s45
private theorem loc6668_301_s46 : slab 28 10000 6668 3 0 1 46 = 1446373766 := by decide +kernel
private theorem loc6668_301_47 : total 47 (slab 28 10000 6668 3 0 1) = 752342768386281 :=
  total_step loc6668_301_46 loc6668_301_s46
private theorem loc6668_301_s47 : slab 28 10000 6668 3 0 1 47 = 1157855739 := by decide +kernel
private theorem loc6668_301_48 : total 48 (slab 28 10000 6668 3 0 1) = 752343926242020 :=
  total_step loc6668_301_47 loc6668_301_s47
private theorem loc6668_301_s48 : slab 28 10000 6668 3 0 1 48 = 935674751 := by decide +kernel
private theorem loc6668_301_49 : total 49 (slab 28 10000 6668 3 0 1) = 752344861916771 :=
  total_step loc6668_301_48 loc6668_301_s48
private theorem loc6668_301_s49 : slab 28 10000 6668 3 0 1 49 = 762504726 := by decide +kernel
private theorem loc6668_301_50 : total 50 (slab 28 10000 6668 3 0 1) = 752345624421497 :=
  total_step loc6668_301_49 loc6668_301_s49
private theorem loc6668_301_s50 : slab 28 10000 6668 3 0 1 50 = 626076785 := by decide +kernel
private theorem loc6668_301_51 : total 51 (slab 28 10000 6668 3 0 1) = 752346250498282 :=
  total_step loc6668_301_50 loc6668_301_s50
private theorem loc6668_301_s51 : slab 28 10000 6668 3 0 1 51 = 517557593 := by decide +kernel
private theorem loc6668_301_52 : total 52 (slab 28 10000 6668 3 0 1) = 752346768055875 :=
  total_step loc6668_301_51 loc6668_301_s51
private theorem loc6668_301_s52 : slab 28 10000 6668 3 0 1 52 = 430489898 := by decide +kernel
private theorem loc6668_301_53 : total 53 (slab 28 10000 6668 3 0 1) = 752347198545773 :=
  total_step loc6668_301_52 loc6668_301_s52
private theorem loc6668_301_s53 : slab 28 10000 6668 3 0 1 53 = 360087955 := by decide +kernel
private theorem loc6668_301_54 : total 54 (slab 28 10000 6668 3 0 1) = 752347558633728 :=
  total_step loc6668_301_53 loc6668_301_s53
private theorem loc6668_301_s54 : slab 28 10000 6668 3 0 1 54 = 302759574 := by decide +kernel
private theorem loc6668_301_55 : total 55 (slab 28 10000 6668 3 0 1) = 752347861393302 :=
  total_step loc6668_301_54 loc6668_301_s54
private theorem loc6668_301_s55 : slab 28 10000 6668 3 0 1 55 = 255777091 := by decide +kernel
private theorem loc6668_301_56 : total 56 (slab 28 10000 6668 3 0 1) = 752348117170393 :=
  total_step loc6668_301_55 loc6668_301_s55
private theorem loc6668_301_s56 : slab 28 10000 6668 3 0 1 56 = 217047297 := by decide +kernel
private theorem loc6668_301_57 : total 57 (slab 28 10000 6668 3 0 1) = 752348334217690 :=
  total_step loc6668_301_56 loc6668_301_s56
private theorem loc6668_301_part : part 28 10000 6668 3 0 1 = 752348334217690 := loc6668_301_57
theorem loc6668_30 : units 28 10000 6668 3 0 = 1445183734695724 := by
  rw [units,loc6668_300_part,loc6668_301_part]

private theorem loc6668_310_0 : total 0 (slab 28 10000 6668 3 1 0) = 0 := rfl
private theorem loc6668_310_s0 : slab 28 10000 6668 3 1 0 0 = 54839646 := by decide +kernel
private theorem loc6668_310_1 : total 1 (slab 28 10000 6668 3 1 0) = 54839646 :=
  total_step loc6668_310_0 loc6668_310_s0
private theorem loc6668_310_s1 : slab 28 10000 6668 3 1 0 1 = 65048574 := by decide +kernel
private theorem loc6668_310_2 : total 2 (slab 28 10000 6668 3 1 0) = 119888220 :=
  total_step loc6668_310_1 loc6668_310_s1
private theorem loc6668_310_s2 : slab 28 10000 6668 3 1 0 2 = 77477456 := by decide +kernel
private theorem loc6668_310_3 : total 3 (slab 28 10000 6668 3 1 0) = 197365676 :=
  total_step loc6668_310_2 loc6668_310_s2
private theorem loc6668_310_s3 : slab 28 10000 6668 3 1 0 3 = 92697056 := by decide +kernel
private theorem loc6668_310_4 : total 4 (slab 28 10000 6668 3 1 0) = 290062732 :=
  total_step loc6668_310_3 loc6668_310_s3
private theorem loc6668_310_s4 : slab 28 10000 6668 3 1 0 4 = 111453606 := by decide +kernel
private theorem loc6668_310_5 : total 5 (slab 28 10000 6668 3 1 0) = 401516338 :=
  total_step loc6668_310_4 loc6668_310_s4
private theorem loc6668_310_s5 : slab 28 10000 6668 3 1 0 5 = 134733848 := by decide +kernel
private theorem loc6668_310_6 : total 6 (slab 28 10000 6668 3 1 0) = 536250186 :=
  total_step loc6668_310_5 loc6668_310_s5
private theorem loc6668_310_s6 : slab 28 10000 6668 3 1 0 6 = 163857262 := by decide +kernel
private theorem loc6668_310_7 : total 7 (slab 28 10000 6668 3 1 0) = 700107448 :=
  total_step loc6668_310_6 loc6668_310_s6
private theorem loc6668_310_s7 : slab 28 10000 6668 3 1 0 7 = 200612696 := by decide +kernel
private theorem loc6668_310_8 : total 8 (slab 28 10000 6668 3 1 0) = 900720144 :=
  total_step loc6668_310_7 loc6668_310_s7
private theorem loc6668_310_s8 : slab 28 10000 6668 3 1 0 8 = 247459060 := by decide +kernel
private theorem loc6668_310_9 : total 9 (slab 28 10000 6668 3 1 0) = 1148179204 :=
  total_step loc6668_310_8 loc6668_310_s8
private theorem loc6668_310_s9 : slab 28 10000 6668 3 1 0 9 = 307829990 := by decide +kernel
private theorem loc6668_310_10 : total 10 (slab 28 10000 6668 3 1 0) = 1456009194 :=
  total_step loc6668_310_9 loc6668_310_s9
private theorem loc6668_310_s10 : slab 28 10000 6668 3 1 0 10 = 386603582 := by decide +kernel
private theorem loc6668_310_11 : total 11 (slab 28 10000 6668 3 1 0) = 1842612776 :=
  total_step loc6668_310_10 loc6668_310_s10
private theorem loc6668_310_s11 : slab 28 10000 6668 3 1 0 11 = 490842280 := by decide +kernel
private theorem loc6668_310_12 : total 12 (slab 28 10000 6668 3 1 0) = 2333455056 :=
  total_step loc6668_310_11 loc6668_310_s11
private theorem loc6668_310_s12 : slab 28 10000 6668 3 1 0 12 = 630988454 := by decide +kernel
private theorem loc6668_310_13 : total 13 (slab 28 10000 6668 3 1 0) = 2964443510 :=
  total_step loc6668_310_12 loc6668_310_s12
private theorem loc6668_310_s13 : slab 28 10000 6668 3 1 0 13 = 822849250 := by decide +kernel
private theorem loc6668_310_14 : total 14 (slab 28 10000 6668 3 1 0) = 3787292760 :=
  total_step loc6668_310_13 loc6668_310_s13
private theorem loc6668_310_s14 : slab 28 10000 6668 3 1 0 14 = 1090993566 := by decide +kernel
private theorem loc6668_310_15 : total 15 (slab 28 10000 6668 3 1 0) = 4878286326 :=
  total_step loc6668_310_14 loc6668_310_s14
private theorem loc6668_310_s15 : slab 28 10000 6668 3 1 0 15 = 1474771602 := by decide +kernel
private theorem loc6668_310_16 : total 16 (slab 28 10000 6668 3 1 0) = 6353057928 :=
  total_step loc6668_310_15 loc6668_310_s15
private theorem loc6668_310_s16 : slab 28 10000 6668 3 1 0 16 = 2039412682 := by decide +kernel
private theorem loc6668_310_17 : total 17 (slab 28 10000 6668 3 1 0) = 8392470610 :=
  total_step loc6668_310_16 loc6668_310_s16
private theorem loc6668_310_s17 : slab 28 10000 6668 3 1 0 17 = 2897439206 := by decide +kernel
private theorem loc6668_310_18 : total 18 (slab 28 10000 6668 3 1 0) = 11289909816 :=
  total_step loc6668_310_17 loc6668_310_s17
private theorem loc6668_310_s18 : slab 28 10000 6668 3 1 0 18 = 4252242538 := by decide +kernel
private theorem loc6668_310_19 : total 19 (slab 28 10000 6668 3 1 0) = 15542152354 :=
  total_step loc6668_310_18 loc6668_310_s18
private theorem loc6668_310_s19 : slab 28 10000 6668 3 1 0 19 = 6492503502 := by decide +kernel
private theorem loc6668_310_20 : total 20 (slab 28 10000 6668 3 1 0) = 22034655856 :=
  total_step loc6668_310_19 loc6668_310_s19
private theorem loc6668_310_s20 : slab 28 10000 6668 3 1 0 20 = 10412809902 := by decide +kernel
private theorem loc6668_310_21 : total 21 (slab 28 10000 6668 3 1 0) = 32447465758 :=
  total_step loc6668_310_20 loc6668_310_s20
private theorem loc6668_310_s21 : slab 28 10000 6668 3 1 0 21 = 17779059068 := by decide +kernel
private theorem loc6668_310_22 : total 22 (slab 28 10000 6668 3 1 0) = 50226524826 :=
  total_step loc6668_310_21 loc6668_310_s21
private theorem loc6668_310_s22 : slab 28 10000 6668 3 1 0 22 = 32956094316 := by decide +kernel
private theorem loc6668_310_23 : total 23 (slab 28 10000 6668 3 1 0) = 83182619142 :=
  total_step loc6668_310_22 loc6668_310_s22
private theorem loc6668_310_s23 : slab 28 10000 6668 3 1 0 23 = 68355597272 := by decide +kernel
private theorem loc6668_310_24 : total 24 (slab 28 10000 6668 3 1 0) = 151538216414 :=
  total_step loc6668_310_23 loc6668_310_s23
private theorem loc6668_310_s24 : slab 28 10000 6668 3 1 0 24 = 166719393628 := by decide +kernel
private theorem loc6668_310_25 : total 25 (slab 28 10000 6668 3 1 0) = 318257610042 :=
  total_step loc6668_310_24 loc6668_310_s24
private theorem loc6668_310_s25 : slab 28 10000 6668 3 1 0 25 = 518881019330 := by decide +kernel
private theorem loc6668_310_26 : total 26 (slab 28 10000 6668 3 1 0) = 837138629372 :=
  total_step loc6668_310_25 loc6668_310_s25
private theorem loc6668_310_s26 : slab 28 10000 6668 3 1 0 26 = 2247423313584 := by decide +kernel
private theorem loc6668_310_27 : total 27 (slab 28 10000 6668 3 1 0) = 3084561942956 :=
  total_step loc6668_310_26 loc6668_310_s26
private theorem loc6668_310_s27 : slab 28 10000 6668 3 1 0 27 = 11370249637024 := by decide +kernel
private theorem loc6668_310_28 : total 28 (slab 28 10000 6668 3 1 0) = 14454811579980 :=
  total_step loc6668_310_27 loc6668_310_s27
private theorem loc6668_310_s28 : slab 28 10000 6668 3 1 0 28 = 26503369182218 := by decide +kernel
private theorem loc6668_310_29 : total 29 (slab 28 10000 6668 3 1 0) = 40958180762198 :=
  total_step loc6668_310_28 loc6668_310_s28
private theorem loc6668_310_s29 : slab 28 10000 6668 3 1 0 29 = 11370249637024 := by decide +kernel
private theorem loc6668_310_30 : total 30 (slab 28 10000 6668 3 1 0) = 52328430399222 :=
  total_step loc6668_310_29 loc6668_310_s29
private theorem loc6668_310_s30 : slab 28 10000 6668 3 1 0 30 = 2247423313584 := by decide +kernel
private theorem loc6668_310_31 : total 31 (slab 28 10000 6668 3 1 0) = 54575853712806 :=
  total_step loc6668_310_30 loc6668_310_s30
private theorem loc6668_310_s31 : slab 28 10000 6668 3 1 0 31 = 518881019330 := by decide +kernel
private theorem loc6668_310_32 : total 32 (slab 28 10000 6668 3 1 0) = 55094734732136 :=
  total_step loc6668_310_31 loc6668_310_s31
private theorem loc6668_310_s32 : slab 28 10000 6668 3 1 0 32 = 166719393628 := by decide +kernel
private theorem loc6668_310_33 : total 33 (slab 28 10000 6668 3 1 0) = 55261454125764 :=
  total_step loc6668_310_32 loc6668_310_s32
private theorem loc6668_310_s33 : slab 28 10000 6668 3 1 0 33 = 68355597272 := by decide +kernel
private theorem loc6668_310_34 : total 34 (slab 28 10000 6668 3 1 0) = 55329809723036 :=
  total_step loc6668_310_33 loc6668_310_s33
private theorem loc6668_310_s34 : slab 28 10000 6668 3 1 0 34 = 32956094316 := by decide +kernel
private theorem loc6668_310_35 : total 35 (slab 28 10000 6668 3 1 0) = 55362765817352 :=
  total_step loc6668_310_34 loc6668_310_s34
private theorem loc6668_310_s35 : slab 28 10000 6668 3 1 0 35 = 17779059068 := by decide +kernel
private theorem loc6668_310_36 : total 36 (slab 28 10000 6668 3 1 0) = 55380544876420 :=
  total_step loc6668_310_35 loc6668_310_s35
private theorem loc6668_310_s36 : slab 28 10000 6668 3 1 0 36 = 10412809902 := by decide +kernel
private theorem loc6668_310_37 : total 37 (slab 28 10000 6668 3 1 0) = 55390957686322 :=
  total_step loc6668_310_36 loc6668_310_s36
private theorem loc6668_310_s37 : slab 28 10000 6668 3 1 0 37 = 6492503502 := by decide +kernel
private theorem loc6668_310_38 : total 38 (slab 28 10000 6668 3 1 0) = 55397450189824 :=
  total_step loc6668_310_37 loc6668_310_s37
private theorem loc6668_310_s38 : slab 28 10000 6668 3 1 0 38 = 4252242538 := by decide +kernel
private theorem loc6668_310_39 : total 39 (slab 28 10000 6668 3 1 0) = 55401702432362 :=
  total_step loc6668_310_38 loc6668_310_s38
private theorem loc6668_310_s39 : slab 28 10000 6668 3 1 0 39 = 2897439206 := by decide +kernel
private theorem loc6668_310_40 : total 40 (slab 28 10000 6668 3 1 0) = 55404599871568 :=
  total_step loc6668_310_39 loc6668_310_s39
private theorem loc6668_310_s40 : slab 28 10000 6668 3 1 0 40 = 2039412682 := by decide +kernel
private theorem loc6668_310_41 : total 41 (slab 28 10000 6668 3 1 0) = 55406639284250 :=
  total_step loc6668_310_40 loc6668_310_s40
private theorem loc6668_310_s41 : slab 28 10000 6668 3 1 0 41 = 1474771602 := by decide +kernel
private theorem loc6668_310_42 : total 42 (slab 28 10000 6668 3 1 0) = 55408114055852 :=
  total_step loc6668_310_41 loc6668_310_s41
private theorem loc6668_310_s42 : slab 28 10000 6668 3 1 0 42 = 1090993566 := by decide +kernel
private theorem loc6668_310_43 : total 43 (slab 28 10000 6668 3 1 0) = 55409205049418 :=
  total_step loc6668_310_42 loc6668_310_s42
private theorem loc6668_310_s43 : slab 28 10000 6668 3 1 0 43 = 822849250 := by decide +kernel
private theorem loc6668_310_44 : total 44 (slab 28 10000 6668 3 1 0) = 55410027898668 :=
  total_step loc6668_310_43 loc6668_310_s43
private theorem loc6668_310_s44 : slab 28 10000 6668 3 1 0 44 = 630988454 := by decide +kernel
private theorem loc6668_310_45 : total 45 (slab 28 10000 6668 3 1 0) = 55410658887122 :=
  total_step loc6668_310_44 loc6668_310_s44
private theorem loc6668_310_s45 : slab 28 10000 6668 3 1 0 45 = 490842280 := by decide +kernel
private theorem loc6668_310_46 : total 46 (slab 28 10000 6668 3 1 0) = 55411149729402 :=
  total_step loc6668_310_45 loc6668_310_s45
private theorem loc6668_310_s46 : slab 28 10000 6668 3 1 0 46 = 386603582 := by decide +kernel
private theorem loc6668_310_47 : total 47 (slab 28 10000 6668 3 1 0) = 55411536332984 :=
  total_step loc6668_310_46 loc6668_310_s46
private theorem loc6668_310_s47 : slab 28 10000 6668 3 1 0 47 = 307829990 := by decide +kernel
private theorem loc6668_310_48 : total 48 (slab 28 10000 6668 3 1 0) = 55411844162974 :=
  total_step loc6668_310_47 loc6668_310_s47
private theorem loc6668_310_s48 : slab 28 10000 6668 3 1 0 48 = 247459060 := by decide +kernel
private theorem loc6668_310_49 : total 49 (slab 28 10000 6668 3 1 0) = 55412091622034 :=
  total_step loc6668_310_48 loc6668_310_s48
private theorem loc6668_310_s49 : slab 28 10000 6668 3 1 0 49 = 200612696 := by decide +kernel
private theorem loc6668_310_50 : total 50 (slab 28 10000 6668 3 1 0) = 55412292234730 :=
  total_step loc6668_310_49 loc6668_310_s49
private theorem loc6668_310_s50 : slab 28 10000 6668 3 1 0 50 = 163857262 := by decide +kernel
private theorem loc6668_310_51 : total 51 (slab 28 10000 6668 3 1 0) = 55412456091992 :=
  total_step loc6668_310_50 loc6668_310_s50
private theorem loc6668_310_s51 : slab 28 10000 6668 3 1 0 51 = 134733848 := by decide +kernel
private theorem loc6668_310_52 : total 52 (slab 28 10000 6668 3 1 0) = 55412590825840 :=
  total_step loc6668_310_51 loc6668_310_s51
private theorem loc6668_310_s52 : slab 28 10000 6668 3 1 0 52 = 111453606 := by decide +kernel
private theorem loc6668_310_53 : total 53 (slab 28 10000 6668 3 1 0) = 55412702279446 :=
  total_step loc6668_310_52 loc6668_310_s52
private theorem loc6668_310_s53 : slab 28 10000 6668 3 1 0 53 = 92697056 := by decide +kernel
private theorem loc6668_310_54 : total 54 (slab 28 10000 6668 3 1 0) = 55412794976502 :=
  total_step loc6668_310_53 loc6668_310_s53
private theorem loc6668_310_s54 : slab 28 10000 6668 3 1 0 54 = 77477456 := by decide +kernel
private theorem loc6668_310_55 : total 55 (slab 28 10000 6668 3 1 0) = 55412872453958 :=
  total_step loc6668_310_54 loc6668_310_s54
private theorem loc6668_310_s55 : slab 28 10000 6668 3 1 0 55 = 65048574 := by decide +kernel
private theorem loc6668_310_56 : total 56 (slab 28 10000 6668 3 1 0) = 55412937502532 :=
  total_step loc6668_310_55 loc6668_310_s55
private theorem loc6668_310_s56 : slab 28 10000 6668 3 1 0 56 = 54839646 := by decide +kernel
private theorem loc6668_310_57 : total 57 (slab 28 10000 6668 3 1 0) = 55412992342178 :=
  total_step loc6668_310_56 loc6668_310_s56
private theorem loc6668_310_part : part 28 10000 6668 3 1 0 = 55412992342178 := loc6668_310_57
private theorem loc6668_311_0 : total 0 (slab 28 10000 6668 3 1 1) = 0 := rfl
private theorem loc6668_311_s0 : slab 28 10000 6668 3 1 1 0 = 58317825 := by decide +kernel
private theorem loc6668_311_1 : total 1 (slab 28 10000 6668 3 1 1) = 58317825 :=
  total_step loc6668_311_0 loc6668_311_s0
private theorem loc6668_311_s1 : slab 28 10000 6668 3 1 1 1 = 69238040 := by decide +kernel
private theorem loc6668_311_2 : total 2 (slab 28 10000 6668 3 1 1) = 127555865 :=
  total_step loc6668_311_1 loc6668_311_s1
private theorem loc6668_311_s2 : slab 28 10000 6668 3 1 1 2 = 82552751 := by decide +kernel
private theorem loc6668_311_3 : total 3 (slab 28 10000 6668 3 1 1) = 210108616 :=
  total_step loc6668_311_2 loc6668_311_s2
private theorem loc6668_311_s3 : slab 28 10000 6668 3 1 1 3 = 98885124 := by decide +kernel
private theorem loc6668_311_4 : total 4 (slab 28 10000 6668 3 1 1) = 308993740 :=
  total_step loc6668_311_3 loc6668_311_s3
private theorem loc6668_311_s4 : slab 28 10000 6668 3 1 1 4 = 119052583 := by decide +kernel
private theorem loc6668_311_5 : total 5 (slab 28 10000 6668 3 1 1) = 428046323 :=
  total_step loc6668_311_4 loc6668_311_s4
private theorem loc6668_311_s5 : slab 28 10000 6668 3 1 1 5 = 144140028 := by decide +kernel
private theorem loc6668_311_6 : total 6 (slab 28 10000 6668 3 1 1) = 572186351 :=
  total_step loc6668_311_5 loc6668_311_s5
private theorem loc6668_311_s6 : slab 28 10000 6668 3 1 1 6 = 175605238 := by decide +kernel
private theorem loc6668_311_7 : total 7 (slab 28 10000 6668 3 1 1) = 747791589 :=
  total_step loc6668_311_6 loc6668_311_s6
private theorem loc6668_311_s7 : slab 28 10000 6668 3 1 1 7 = 215433110 := by decide +kernel
private theorem loc6668_311_8 : total 8 (slab 28 10000 6668 3 1 1) = 963224699 :=
  total_step loc6668_311_7 loc6668_311_s7
private theorem loc6668_311_s8 : slab 28 10000 6668 3 1 1 8 = 266366299 := by decide +kernel
private theorem loc6668_311_9 : total 9 (slab 28 10000 6668 3 1 1) = 1229590998 :=
  total_step loc6668_311_8 loc6668_311_s8
private theorem loc6668_311_s9 : slab 28 10000 6668 3 1 1 9 = 332256544 := by decide +kernel
private theorem loc6668_311_10 : total 10 (slab 28 10000 6668 3 1 1) = 1561847542 :=
  total_step loc6668_311_9 loc6668_311_s9
private theorem loc6668_311_s10 : slab 28 10000 6668 3 1 1 10 = 418609415 := by decide +kernel
private theorem loc6668_311_11 : total 11 (slab 28 10000 6668 3 1 1) = 1980456957 :=
  total_step loc6668_311_10 loc6668_311_s10
private theorem loc6668_311_s11 : slab 28 10000 6668 3 1 1 11 = 533450442 := by decide +kernel
private theorem loc6668_311_12 : total 12 (slab 28 10000 6668 3 1 1) = 2513907399 :=
  total_step loc6668_311_11 loc6668_311_s11
private theorem loc6668_311_s12 : slab 28 10000 6668 3 1 1 12 = 688736143 := by decide +kernel
private theorem loc6668_311_13 : total 13 (slab 28 10000 6668 3 1 1) = 3202643542 :=
  total_step loc6668_311_12 loc6668_311_s12
private theorem loc6668_311_s13 : slab 28 10000 6668 3 1 1 13 = 902719963 := by decide +kernel
private theorem loc6668_311_14 : total 14 (slab 28 10000 6668 3 1 1) = 4105363505 :=
  total_step loc6668_311_13 loc6668_311_s13
private theorem loc6668_311_s14 : slab 28 10000 6668 3 1 1 14 = 1204045843 := by decide +kernel
private theorem loc6668_311_15 : total 15 (slab 28 10000 6668 3 1 1) = 5309409348 :=
  total_step loc6668_311_14 loc6668_311_s14
private theorem loc6668_311_s15 : slab 28 10000 6668 3 1 1 15 = 1639095756 := by decide +kernel
private theorem loc6668_311_16 : total 16 (slab 28 10000 6668 3 1 1) = 6948505104 :=
  total_step loc6668_311_15 loc6668_311_s15
private theorem loc6668_311_s16 : slab 28 10000 6668 3 1 1 16 = 2285730505 := by decide +kernel
private theorem loc6668_311_17 : total 17 (slab 28 10000 6668 3 1 1) = 9234235609 :=
  total_step loc6668_311_16 loc6668_311_s16
private theorem loc6668_311_s17 : slab 28 10000 6668 3 1 1 17 = 3280255481 := by decide +kernel
private theorem loc6668_311_18 : total 18 (slab 28 10000 6668 3 1 1) = 12514491090 :=
  total_step loc6668_311_17 loc6668_311_s17
private theorem loc6668_311_s18 : slab 28 10000 6668 3 1 1 18 = 4873384704 := by decide +kernel
private theorem loc6668_311_19 : total 19 (slab 28 10000 6668 3 1 1) = 17387875794 :=
  total_step loc6668_311_18 loc6668_311_s18
private theorem loc6668_311_s19 : slab 28 10000 6668 3 1 1 19 = 7554397218 := by decide +kernel
private theorem loc6668_311_20 : total 20 (slab 28 10000 6668 3 1 1) = 24942273012 :=
  total_step loc6668_311_19 loc6668_311_s19
private theorem loc6668_311_s20 : slab 28 10000 6668 3 1 1 20 = 12349663334 := by decide +kernel
private theorem loc6668_311_21 : total 21 (slab 28 10000 6668 3 1 1) = 37291936346 :=
  total_step loc6668_311_20 loc6668_311_s20
private theorem loc6668_311_s21 : slab 28 10000 6668 3 1 1 21 = 21615519409 := by decide +kernel
private theorem loc6668_311_22 : total 22 (slab 28 10000 6668 3 1 1) = 58907455755 :=
  total_step loc6668_311_21 loc6668_311_s21
private theorem loc6668_311_s22 : slab 28 10000 6668 3 1 1 22 = 41428330875 := by decide +kernel
private theorem loc6668_311_23 : total 23 (slab 28 10000 6668 3 1 1) = 100335786630 :=
  total_step loc6668_311_22 loc6668_311_s22
private theorem loc6668_311_s23 : slab 28 10000 6668 3 1 1 23 = 90111886787 := by decide +kernel
private theorem loc6668_311_24 : total 24 (slab 28 10000 6668 3 1 1) = 190447673417 :=
  total_step loc6668_311_23 loc6668_311_s23
private theorem loc6668_311_s24 : slab 28 10000 6668 3 1 1 24 = 237142909416 := by decide +kernel
private theorem loc6668_311_25 : total 25 (slab 28 10000 6668 3 1 1) = 427590582833 :=
  total_step loc6668_311_24 loc6668_311_s24
private theorem loc6668_311_s25 : slab 28 10000 6668 3 1 1 25 = 876365090365 := by decide +kernel
private theorem loc6668_311_26 : total 26 (slab 28 10000 6668 3 1 1) = 1303955673198 :=
  total_step loc6668_311_25 loc6668_311_s25
private theorem loc6668_311_s26 : slab 28 10000 6668 3 1 1 26 = 7056189393655 := by decide +kernel
private theorem loc6668_311_27 : total 27 (slab 28 10000 6668 3 1 1) = 8360145066853 :=
  total_step loc6668_311_26 loc6668_311_s26
private theorem loc6668_311_s27 : slab 28 10000 6668 3 1 1 27 = 228647059650010 := by decide +kernel
private theorem loc6668_311_28 : total 28 (slab 28 10000 6668 3 1 1) = 237007204716863 :=
  total_step loc6668_311_27 loc6668_311_s27
private theorem loc6668_311_s28 : slab 28 10000 6668 3 1 1 28 = 408413629835956 := by decide +kernel
private theorem loc6668_311_29 : total 29 (slab 28 10000 6668 3 1 1) = 645420834552819 :=
  total_step loc6668_311_28 loc6668_311_s28
private theorem loc6668_311_s29 : slab 28 10000 6668 3 1 1 29 = 19690843245239 := by decide +kernel
private theorem loc6668_311_30 : total 30 (slab 28 10000 6668 3 1 1) = 665111677798058 :=
  total_step loc6668_311_29 loc6668_311_s29
private theorem loc6668_311_s30 : slab 28 10000 6668 3 1 1 30 = 1554352401455 := by decide +kernel
private theorem loc6668_311_31 : total 31 (slab 28 10000 6668 3 1 1) = 666666030199513 :=
  total_step loc6668_311_30 loc6668_311_s30
private theorem loc6668_311_s31 : slab 28 10000 6668 3 1 1 31 = 348647378347 := by decide +kernel
private theorem loc6668_311_32 : total 32 (slab 28 10000 6668 3 1 1) = 667014677577860 :=
  total_step loc6668_311_31 loc6668_311_s31
private theorem loc6668_311_s32 : slab 28 10000 6668 3 1 1 32 = 121248635790 := by decide +kernel
private theorem loc6668_311_33 : total 33 (slab 28 10000 6668 3 1 1) = 667135926213650 :=
  total_step loc6668_311_32 loc6668_311_s32
private theorem loc6668_311_s33 : slab 28 10000 6668 3 1 1 33 = 52803685494 := by decide +kernel
private theorem loc6668_311_34 : total 34 (slab 28 10000 6668 3 1 1) = 667188729899144 :=
  total_step loc6668_311_33 loc6668_311_s33
private theorem loc6668_311_s34 : slab 28 10000 6668 3 1 1 34 = 26542366313 := by decide +kernel
private theorem loc6668_311_35 : total 35 (slab 28 10000 6668 3 1 1) = 667215272265457 :=
  total_step loc6668_311_34 loc6668_311_s34
private theorem loc6668_311_s35 : slab 28 10000 6668 3 1 1 35 = 14756220313 := by decide +kernel
private theorem loc6668_311_36 : total 36 (slab 28 10000 6668 3 1 1) = 667230028485770 :=
  total_step loc6668_311_35 loc6668_311_s35
private theorem loc6668_311_s36 : slab 28 10000 6668 3 1 1 36 = 8840353592 := by decide +kernel
private theorem loc6668_311_37 : total 37 (slab 28 10000 6668 3 1 1) = 667238868839362 :=
  total_step loc6668_311_36 loc6668_311_s36
private theorem loc6668_311_s37 : slab 28 10000 6668 3 1 1 37 = 5610071976 := by decide +kernel
private theorem loc6668_311_38 : total 38 (slab 28 10000 6668 3 1 1) = 667244478911338 :=
  total_step loc6668_311_37 loc6668_311_s37
private theorem loc6668_311_s38 : slab 28 10000 6668 3 1 1 38 = 3726339920 := by decide +kernel
private theorem loc6668_311_39 : total 39 (slab 28 10000 6668 3 1 1) = 667248205251258 :=
  total_step loc6668_311_38 loc6668_311_s38
private theorem loc6668_311_s39 : slab 28 10000 6668 3 1 1 39 = 2568306547 := by decide +kernel
private theorem loc6668_311_40 : total 40 (slab 28 10000 6668 3 1 1) = 667250773557805 :=
  total_step loc6668_311_39 loc6668_311_s39
private theorem loc6668_311_s40 : slab 28 10000 6668 3 1 1 40 = 1824894406 := by decide +kernel
private theorem loc6668_311_41 : total 41 (slab 28 10000 6668 3 1 1) = 667252598452211 :=
  total_step loc6668_311_40 loc6668_311_s40
private theorem loc6668_311_s41 : slab 28 10000 6668 3 1 1 41 = 1330083064 := by decide +kernel
private theorem loc6668_311_42 : total 42 (slab 28 10000 6668 3 1 1) = 667253928535275 :=
  total_step loc6668_311_41 loc6668_311_s41
private theorem loc6668_311_s42 : slab 28 10000 6668 3 1 1 42 = 990501186 := by decide +kernel
private theorem loc6668_311_43 : total 43 (slab 28 10000 6668 3 1 1) = 667254919036461 :=
  total_step loc6668_311_42 loc6668_311_s42
private theorem loc6668_311_s43 : slab 28 10000 6668 3 1 1 43 = 751259988 := by decide +kernel
private theorem loc6668_311_44 : total 44 (slab 28 10000 6668 3 1 1) = 667255670296449 :=
  total_step loc6668_311_43 loc6668_311_s43
private theorem loc6668_311_s44 : slab 28 10000 6668 3 1 1 44 = 578847045 := by decide +kernel
private theorem loc6668_311_45 : total 45 (slab 28 10000 6668 3 1 1) = 667256249143494 :=
  total_step loc6668_311_44 loc6668_311_s44
private theorem loc6668_311_s45 : slab 28 10000 6668 3 1 1 45 = 452118447 := by decide +kernel
private theorem loc6668_311_46 : total 46 (slab 28 10000 6668 3 1 1) = 667256701261941 :=
  total_step loc6668_311_45 loc6668_311_s45
private theorem loc6668_311_s46 : slab 28 10000 6668 3 1 1 46 = 357345016 := by decide +kernel
private theorem loc6668_311_47 : total 47 (slab 28 10000 6668 3 1 1) = 667257058606957 :=
  total_step loc6668_311_46 loc6668_311_s46
private theorem loc6668_311_s47 : slab 28 10000 6668 3 1 1 47 = 285382805 := by decide +kernel
private theorem loc6668_311_48 : total 48 (slab 28 10000 6668 3 1 1) = 667257343989762 :=
  total_step loc6668_311_47 loc6668_311_s47
private theorem loc6668_311_s48 : slab 28 10000 6668 3 1 1 48 = 230001841 := by decide +kernel
private theorem loc6668_311_49 : total 49 (slab 28 10000 6668 3 1 1) = 667257573991603 :=
  total_step loc6668_311_48 loc6668_311_s48
private theorem loc6668_311_s49 : slab 28 10000 6668 3 1 1 49 = 186871020 := by decide +kernel
private theorem loc6668_311_50 : total 50 (slab 28 10000 6668 3 1 1) = 667257760862623 :=
  total_step loc6668_311_49 loc6668_311_s49
private theorem loc6668_311_s50 : slab 28 10000 6668 3 1 1 50 = 152922995 := by decide +kernel
private theorem loc6668_311_51 : total 51 (slab 28 10000 6668 3 1 1) = 667257913785618 :=
  total_step loc6668_311_50 loc6668_311_s50
private theorem loc6668_311_s51 : slab 28 10000 6668 3 1 1 51 = 125949327 := by decide +kernel
private theorem loc6668_311_52 : total 52 (slab 28 10000 6668 3 1 1) = 667258039734945 :=
  total_step loc6668_311_51 loc6668_311_s51
private theorem loc6668_311_s52 : slab 28 10000 6668 3 1 1 52 = 104335379 := by decide +kernel
private theorem loc6668_311_53 : total 53 (slab 28 10000 6668 3 1 1) = 667258144070324 :=
  total_step loc6668_311_52 loc6668_311_s52
private theorem loc6668_311_s53 : slab 28 10000 6668 3 1 1 53 = 86884681 := by decide +kernel
private theorem loc6668_311_54 : total 54 (slab 28 10000 6668 3 1 1) = 667258230955005 :=
  total_step loc6668_311_53 loc6668_311_s53
private theorem loc6668_311_s54 : slab 28 10000 6668 3 1 1 54 = 72698767 := by decide +kernel
private theorem loc6668_311_55 : total 55 (slab 28 10000 6668 3 1 1) = 667258303653772 :=
  total_step loc6668_311_54 loc6668_311_s54
private theorem loc6668_311_s55 : slab 28 10000 6668 3 1 1 55 = 61095474 := by decide +kernel
private theorem loc6668_311_56 : total 56 (slab 28 10000 6668 3 1 1) = 667258364749246 :=
  total_step loc6668_311_55 loc6668_311_s55
private theorem loc6668_311_s56 : slab 28 10000 6668 3 1 1 56 = 51551415 := by decide +kernel
private theorem loc6668_311_57 : total 57 (slab 28 10000 6668 3 1 1) = 667258416300661 :=
  total_step loc6668_311_56 loc6668_311_s56
private theorem loc6668_311_part : part 28 10000 6668 3 1 1 = 667258416300661 := loc6668_311_57
theorem loc6668_31 : units 28 10000 6668 3 1 = 722671408642839 := by
  rw [units,loc6668_310_part,loc6668_311_part]

private theorem loc6668_600_0 : total 0 (slab 10 10000 6668 6 0 0) = 0 := rfl
private theorem loc6668_600_s0 : slab 10 10000 6668 6 0 0 0 = 15468 := by decide +kernel
private theorem loc6668_600_1 : total 1 (slab 10 10000 6668 6 0 0) = 15468 :=
  total_step loc6668_600_0 loc6668_600_s0
private theorem loc6668_600_s1 : slab 10 10000 6668 6 0 0 1 = 45533 := by decide +kernel
private theorem loc6668_600_2 : total 2 (slab 10 10000 6668 6 0 0) = 61001 :=
  total_step loc6668_600_1 loc6668_600_s1
private theorem loc6668_600_s2 : slab 10 10000 6668 6 0 0 2 = 149747 := by decide +kernel
private theorem loc6668_600_3 : total 3 (slab 10 10000 6668 6 0 0) = 210748 :=
  total_step loc6668_600_2 loc6668_600_s2
private theorem loc6668_600_s3 : slab 10 10000 6668 6 0 0 3 = 572506 := by decide +kernel
private theorem loc6668_600_4 : total 4 (slab 10 10000 6668 6 0 0) = 783254 :=
  total_step loc6668_600_3 loc6668_600_s3
private theorem loc6668_600_s4 : slab 10 10000 6668 6 0 0 4 = 2679722 := by decide +kernel
private theorem loc6668_600_5 : total 5 (slab 10 10000 6668 6 0 0) = 3462976 :=
  total_step loc6668_600_4 loc6668_600_s4
private theorem loc6668_600_s5 : slab 10 10000 6668 6 0 0 5 = 16603979 := by decide +kernel
private theorem loc6668_600_6 : total 6 (slab 10 10000 6668 6 0 0) = 20066955 :=
  total_step loc6668_600_5 loc6668_600_s5
private theorem loc6668_600_s6 : slab 10 10000 6668 6 0 0 6 = 155072375 := by decide +kernel
private theorem loc6668_600_7 : total 7 (slab 10 10000 6668 6 0 0) = 175139330 :=
  total_step loc6668_600_6 loc6668_600_s6
private theorem loc6668_600_s7 : slab 10 10000 6668 6 0 0 7 = 2827088539 := by decide +kernel
private theorem loc6668_600_8 : total 8 (slab 10 10000 6668 6 0 0) = 3002227869 :=
  total_step loc6668_600_7 loc6668_600_s7
private theorem loc6668_600_s8 : slab 10 10000 6668 6 0 0 8 = 198989593050 := by decide +kernel
private theorem loc6668_600_9 : total 9 (slab 10 10000 6668 6 0 0) = 201991820919 :=
  total_step loc6668_600_8 loc6668_600_s8
private theorem loc6668_600_s9 : slab 10 10000 6668 6 0 0 9 = 200453382311339 := by decide +kernel
private theorem loc6668_600_10 : total 10 (slab 10 10000 6668 6 0 0) = 200655374132258 :=
  total_step loc6668_600_9 loc6668_600_s9
private theorem loc6668_600_s10 : slab 10 10000 6668 6 0 0 10 = 200774260015984 := by decide +kernel
private theorem loc6668_600_11 : total 11 (slab 10 10000 6668 6 0 0) = 401429634148242 :=
  total_step loc6668_600_10 loc6668_600_s10
private theorem loc6668_600_s11 : slab 10 10000 6668 6 0 0 11 = 200453382311339 := by decide +kernel
private theorem loc6668_600_12 : total 12 (slab 10 10000 6668 6 0 0) = 601883016459581 :=
  total_step loc6668_600_11 loc6668_600_s11
private theorem loc6668_600_s12 : slab 10 10000 6668 6 0 0 12 = 198989593050 := by decide +kernel
private theorem loc6668_600_13 : total 13 (slab 10 10000 6668 6 0 0) = 602082006052631 :=
  total_step loc6668_600_12 loc6668_600_s12
private theorem loc6668_600_s13 : slab 10 10000 6668 6 0 0 13 = 2827088539 := by decide +kernel
private theorem loc6668_600_14 : total 14 (slab 10 10000 6668 6 0 0) = 602084833141170 :=
  total_step loc6668_600_13 loc6668_600_s13
private theorem loc6668_600_s14 : slab 10 10000 6668 6 0 0 14 = 155072375 := by decide +kernel
private theorem loc6668_600_15 : total 15 (slab 10 10000 6668 6 0 0) = 602084988213545 :=
  total_step loc6668_600_14 loc6668_600_s14
private theorem loc6668_600_s15 : slab 10 10000 6668 6 0 0 15 = 16603979 := by decide +kernel
private theorem loc6668_600_16 : total 16 (slab 10 10000 6668 6 0 0) = 602085004817524 :=
  total_step loc6668_600_15 loc6668_600_s15
private theorem loc6668_600_s16 : slab 10 10000 6668 6 0 0 16 = 2679722 := by decide +kernel
private theorem loc6668_600_17 : total 17 (slab 10 10000 6668 6 0 0) = 602085007497246 :=
  total_step loc6668_600_16 loc6668_600_s16
private theorem loc6668_600_s17 : slab 10 10000 6668 6 0 0 17 = 572506 := by decide +kernel
private theorem loc6668_600_18 : total 18 (slab 10 10000 6668 6 0 0) = 602085008069752 :=
  total_step loc6668_600_17 loc6668_600_s17
private theorem loc6668_600_s18 : slab 10 10000 6668 6 0 0 18 = 149747 := by decide +kernel
private theorem loc6668_600_19 : total 19 (slab 10 10000 6668 6 0 0) = 602085008219499 :=
  total_step loc6668_600_18 loc6668_600_s18
private theorem loc6668_600_s19 : slab 10 10000 6668 6 0 0 19 = 45533 := by decide +kernel
private theorem loc6668_600_20 : total 20 (slab 10 10000 6668 6 0 0) = 602085008265032 :=
  total_step loc6668_600_19 loc6668_600_s19
private theorem loc6668_600_s20 : slab 10 10000 6668 6 0 0 20 = 15468 := by decide +kernel
private theorem loc6668_600_21 : total 21 (slab 10 10000 6668 6 0 0) = 602085008280500 :=
  total_step loc6668_600_20 loc6668_600_s20
private theorem loc6668_600_part : part 10 10000 6668 6 0 0 = 602085008280500 := loc6668_600_21
private theorem loc6668_601_0 : total 0 (slab 10 10000 6668 6 0 1) = 0 := rfl
private theorem loc6668_601_s0 : slab 10 10000 6668 6 0 1 0 = 22066 := by decide +kernel
private theorem loc6668_601_1 : total 1 (slab 10 10000 6668 6 0 1) = 22066 :=
  total_step loc6668_601_0 loc6668_601_s0
private theorem loc6668_601_s1 : slab 10 10000 6668 6 0 1 1 = 66940 := by decide +kernel
private theorem loc6668_601_2 : total 2 (slab 10 10000 6668 6 0 1) = 89006 :=
  total_step loc6668_601_1 loc6668_601_s1
private theorem loc6668_601_s2 : slab 10 10000 6668 6 0 1 2 = 230058 := by decide +kernel
private theorem loc6668_601_3 : total 3 (slab 10 10000 6668 6 0 1) = 319064 :=
  total_step loc6668_601_2 loc6668_601_s2
private theorem loc6668_601_s3 : slab 10 10000 6668 6 0 1 3 = 933718 := by decide +kernel
private theorem loc6668_601_4 : total 4 (slab 10 10000 6668 6 0 1) = 1252782 :=
  total_step loc6668_601_3 loc6668_601_s3
private theorem loc6668_601_s4 : slab 10 10000 6668 6 0 1 4 = 4747246 := by decide +kernel
private theorem loc6668_601_5 : total 5 (slab 10 10000 6668 6 0 1) = 6000028 :=
  total_step loc6668_601_4 loc6668_601_s4
private theorem loc6668_601_s5 : slab 10 10000 6668 6 0 1 5 = 33076134 := by decide +kernel
private theorem loc6668_601_6 : total 6 (slab 10 10000 6668 6 0 1) = 39076162 :=
  total_step loc6668_601_5 loc6668_601_s5
private theorem loc6668_601_s6 : slab 10 10000 6668 6 0 1 6 = 366649840 := by decide +kernel
private theorem loc6668_601_7 : total 7 (slab 10 10000 6668 6 0 1) = 405726002 :=
  total_step loc6668_601_6 loc6668_601_s6
private theorem loc6668_601_s7 : slab 10 10000 6668 6 0 1 7 = 8377077560 := by decide +kernel
private theorem loc6668_601_8 : total 8 (slab 10 10000 6668 6 0 1) = 8782803562 :=
  total_step loc6668_601_7 loc6668_601_s7
private theorem loc6668_601_s8 : slab 10 10000 6668 6 0 1 8 = 576527587352 := by decide +kernel
private theorem loc6668_601_9 : total 9 (slab 10 10000 6668 6 0 1) = 585310390914 :=
  total_step loc6668_601_8 loc6668_601_s8
private theorem loc6668_601_s9 : slab 10 10000 6668 6 0 1 9 = 206119644042832 := by decide +kernel
private theorem loc6668_601_10 : total 10 (slab 10 10000 6668 6 0 1) = 206704954433746 :=
  total_step loc6668_601_9 loc6668_601_s9
private theorem loc6668_601_s10 : slab 10 10000 6668 6 0 1 10 = 400239726887996 := by decide +kernel
private theorem loc6668_601_11 : total 11 (slab 10 10000 6668 6 0 1) = 606944681321742 :=
  total_step loc6668_601_10 loc6668_601_s10
private theorem loc6668_601_s11 : slab 10 10000 6668 6 0 1 11 = 3683822356330 := by decide +kernel
private theorem loc6668_601_12 : total 12 (slab 10 10000 6668 6 0 1) = 610628503678072 :=
  total_step loc6668_601_11 loc6668_601_s11
private theorem loc6668_601_s12 : slab 10 10000 6668 6 0 1 12 = 29715769898 := by decide +kernel
private theorem loc6668_601_13 : total 13 (slab 10 10000 6668 6 0 1) = 610658219447970 :=
  total_step loc6668_601_12 loc6668_601_s12
private theorem loc6668_601_s13 : slab 10 10000 6668 6 0 1 13 = 943729812 := by decide +kernel
private theorem loc6668_601_14 : total 14 (slab 10 10000 6668 6 0 1) = 610659163177782 :=
  total_step loc6668_601_13 loc6668_601_s13
private theorem loc6668_601_s14 : slab 10 10000 6668 6 0 1 14 = 69349030 := by decide +kernel
private theorem loc6668_601_15 : total 15 (slab 10 10000 6668 6 0 1) = 610659232526812 :=
  total_step loc6668_601_14 loc6668_601_s14
private theorem loc6668_601_s15 : slab 10 10000 6668 6 0 1 15 = 8703850 := by decide +kernel
private theorem loc6668_601_16 : total 16 (slab 10 10000 6668 6 0 1) = 610659241230662 :=
  total_step loc6668_601_15 loc6668_601_s15
private theorem loc6668_601_s16 : slab 10 10000 6668 6 0 1 16 = 1559416 := by decide +kernel
private theorem loc6668_601_17 : total 17 (slab 10 10000 6668 6 0 1) = 610659242790078 :=
  total_step loc6668_601_16 loc6668_601_s16
private theorem loc6668_601_s17 : slab 10 10000 6668 6 0 1 17 = 358692 := by decide +kernel
private theorem loc6668_601_18 : total 18 (slab 10 10000 6668 6 0 1) = 610659243148770 :=
  total_step loc6668_601_17 loc6668_601_s17
private theorem loc6668_601_s18 : slab 10 10000 6668 6 0 1 18 = 98978 := by decide +kernel
private theorem loc6668_601_19 : total 19 (slab 10 10000 6668 6 0 1) = 610659243247748 :=
  total_step loc6668_601_18 loc6668_601_s18
private theorem loc6668_601_s19 : slab 10 10000 6668 6 0 1 19 = 31252 := by decide +kernel
private theorem loc6668_601_20 : total 20 (slab 10 10000 6668 6 0 1) = 610659243279000 :=
  total_step loc6668_601_19 loc6668_601_s19
private theorem loc6668_601_s20 : slab 10 10000 6668 6 0 1 20 = 10924 := by decide +kernel
private theorem loc6668_601_21 : total 21 (slab 10 10000 6668 6 0 1) = 610659243289924 :=
  total_step loc6668_601_20 loc6668_601_s20
private theorem loc6668_601_part : part 10 10000 6668 6 0 1 = 610659243289924 := loc6668_601_21
theorem loc6668_60 : units 10 10000 6668 6 0 = 1212744251570424 := by
  rw [units,loc6668_600_part,loc6668_601_part]

private theorem loc6668_610_0 : total 0 (slab 10 10000 6668 6 1 0) = 0 := rfl
private theorem loc6668_610_s0 : slab 10 10000 6668 6 1 0 0 = 1830 := by decide +kernel
private theorem loc6668_610_1 : total 1 (slab 10 10000 6668 6 1 0) = 1830 :=
  total_step loc6668_610_0 loc6668_610_s0
private theorem loc6668_610_s1 : slab 10 10000 6668 6 1 0 1 = 5574 := by decide +kernel
private theorem loc6668_610_2 : total 2 (slab 10 10000 6668 6 1 0) = 7404 :=
  total_step loc6668_610_1 loc6668_610_s1
private theorem loc6668_610_s2 : slab 10 10000 6668 6 1 0 2 = 18588 := by decide +kernel
private theorem loc6668_610_3 : total 3 (slab 10 10000 6668 6 1 0) = 25992 :=
  total_step loc6668_610_2 loc6668_610_s2
private theorem loc6668_610_s3 : slab 10 10000 6668 6 1 0 3 = 71400 := by decide +kernel
private theorem loc6668_610_4 : total 4 (slab 10 10000 6668 6 1 0) = 97392 :=
  total_step loc6668_610_3 loc6668_610_s3
private theorem loc6668_610_s4 : slab 10 10000 6668 6 1 0 4 = 334646 := by decide +kernel
private theorem loc6668_610_5 : total 5 (slab 10 10000 6668 6 1 0) = 432038 :=
  total_step loc6668_610_4 loc6668_610_s4
private theorem loc6668_610_s5 : slab 10 10000 6668 6 1 0 5 = 2068388 := by decide +kernel
private theorem loc6668_610_6 : total 6 (slab 10 10000 6668 6 1 0) = 2500426 :=
  total_step loc6668_610_5 loc6668_610_s5
private theorem loc6668_610_s6 : slab 10 10000 6668 6 1 0 6 = 18823934 := by decide +kernel
private theorem loc6668_610_7 : total 7 (slab 10 10000 6668 6 1 0) = 21324360 :=
  total_step loc6668_610_6 loc6668_610_s6
private theorem loc6668_610_s7 : slab 10 10000 6668 6 1 0 7 = 285496536 := by decide +kernel
private theorem loc6668_610_8 : total 8 (slab 10 10000 6668 6 1 0) = 306820896 :=
  total_step loc6668_610_7 loc6668_610_s7
private theorem loc6668_610_s8 : slab 10 10000 6668 6 1 0 8 = 7304472586 := by decide +kernel
private theorem loc6668_610_9 : total 9 (slab 10 10000 6668 6 1 0) = 7611293482 :=
  total_step loc6668_610_8 loc6668_610_s8
private theorem loc6668_610_s9 : slab 10 10000 6668 6 1 0 9 = 188421063542 := by decide +kernel
private theorem loc6668_610_10 : total 10 (slab 10 10000 6668 6 1 0) = 196032357024 :=
  total_step loc6668_610_9 loc6668_610_s9
private theorem loc6668_610_s10 : slab 10 10000 6668 6 1 0 10 = 1015754110034 := by decide +kernel
private theorem loc6668_610_11 : total 11 (slab 10 10000 6668 6 1 0) = 1211786467058 :=
  total_step loc6668_610_10 loc6668_610_s10
private theorem loc6668_610_s11 : slab 10 10000 6668 6 1 0 11 = 188421063542 := by decide +kernel
private theorem loc6668_610_12 : total 12 (slab 10 10000 6668 6 1 0) = 1400207530600 :=
  total_step loc6668_610_11 loc6668_610_s11
private theorem loc6668_610_s12 : slab 10 10000 6668 6 1 0 12 = 7304472586 := by decide +kernel
private theorem loc6668_610_13 : total 13 (slab 10 10000 6668 6 1 0) = 1407512003186 :=
  total_step loc6668_610_12 loc6668_610_s12
private theorem loc6668_610_s13 : slab 10 10000 6668 6 1 0 13 = 285496536 := by decide +kernel
private theorem loc6668_610_14 : total 14 (slab 10 10000 6668 6 1 0) = 1407797499722 :=
  total_step loc6668_610_13 loc6668_610_s13
private theorem loc6668_610_s14 : slab 10 10000 6668 6 1 0 14 = 18823934 := by decide +kernel
private theorem loc6668_610_15 : total 15 (slab 10 10000 6668 6 1 0) = 1407816323656 :=
  total_step loc6668_610_14 loc6668_610_s14
private theorem loc6668_610_s15 : slab 10 10000 6668 6 1 0 15 = 2068388 := by decide +kernel
private theorem loc6668_610_16 : total 16 (slab 10 10000 6668 6 1 0) = 1407818392044 :=
  total_step loc6668_610_15 loc6668_610_s15
private theorem loc6668_610_s16 : slab 10 10000 6668 6 1 0 16 = 334646 := by decide +kernel
private theorem loc6668_610_17 : total 17 (slab 10 10000 6668 6 1 0) = 1407818726690 :=
  total_step loc6668_610_16 loc6668_610_s16
private theorem loc6668_610_s17 : slab 10 10000 6668 6 1 0 17 = 71400 := by decide +kernel
private theorem loc6668_610_18 : total 18 (slab 10 10000 6668 6 1 0) = 1407818798090 :=
  total_step loc6668_610_17 loc6668_610_s17
private theorem loc6668_610_s18 : slab 10 10000 6668 6 1 0 18 = 18588 := by decide +kernel
private theorem loc6668_610_19 : total 19 (slab 10 10000 6668 6 1 0) = 1407818816678 :=
  total_step loc6668_610_18 loc6668_610_s18
private theorem loc6668_610_s19 : slab 10 10000 6668 6 1 0 19 = 5574 := by decide +kernel
private theorem loc6668_610_20 : total 20 (slab 10 10000 6668 6 1 0) = 1407818822252 :=
  total_step loc6668_610_19 loc6668_610_s19
private theorem loc6668_610_s20 : slab 10 10000 6668 6 1 0 20 = 1830 := by decide +kernel
private theorem loc6668_610_21 : total 21 (slab 10 10000 6668 6 1 0) = 1407818824082 :=
  total_step loc6668_610_20 loc6668_610_s20
private theorem loc6668_610_part : part 10 10000 6668 6 1 0 = 1407818824082 := loc6668_610_21
private theorem loc6668_611_0 : total 0 (slab 10 10000 6668 6 1 1) = 0 := rfl
private theorem loc6668_611_s0 : slab 10 10000 6668 6 1 1 0 = 2622 := by decide +kernel
private theorem loc6668_611_1 : total 1 (slab 10 10000 6668 6 1 1) = 2622 :=
  total_step loc6668_611_0 loc6668_611_s0
private theorem loc6668_611_s1 : slab 10 10000 6668 6 1 1 1 = 8244 := by decide +kernel
private theorem loc6668_611_2 : total 2 (slab 10 10000 6668 6 1 1) = 10866 :=
  total_step loc6668_611_1 loc6668_611_s1
private theorem loc6668_611_s2 : slab 10 10000 6668 6 1 1 2 = 28618 := by decide +kernel
private theorem loc6668_611_3 : total 3 (slab 10 10000 6668 6 1 1) = 39484 :=
  total_step loc6668_611_2 loc6668_611_s2
private theorem loc6668_611_s3 : slab 10 10000 6668 6 1 1 3 = 116534 := by decide +kernel
private theorem loc6668_611_4 : total 4 (slab 10 10000 6668 6 1 1) = 156018 :=
  total_step loc6668_611_3 loc6668_611_s3
private theorem loc6668_611_s4 : slab 10 10000 6668 6 1 1 4 = 593514 := by decide +kernel
private theorem loc6668_611_5 : total 5 (slab 10 10000 6668 6 1 1) = 749532 :=
  total_step loc6668_611_4 loc6668_611_s4
private theorem loc6668_611_s5 : slab 10 10000 6668 6 1 1 5 = 4161412 := by decide +kernel
private theorem loc6668_611_6 : total 6 (slab 10 10000 6668 6 1 1) = 4910944 :=
  total_step loc6668_611_5 loc6668_611_s5
private theorem loc6668_611_s6 : slab 10 10000 6668 6 1 1 6 = 48443438 := by decide +kernel
private theorem loc6668_611_7 : total 7 (slab 10 10000 6668 6 1 1) = 53354382 :=
  total_step loc6668_611_6 loc6668_611_s6
private theorem loc6668_611_s7 : slab 10 10000 6668 6 1 1 7 = 1428263048 := by decide +kernel
private theorem loc6668_611_8 : total 8 (slab 10 10000 6668 6 1 1) = 1481617430 :=
  total_step loc6668_611_7 loc6668_611_s7
private theorem loc6668_611_s8 : slab 10 10000 6668 6 1 1 8 = 189673039752 := by decide +kernel
private theorem loc6668_611_9 : total 9 (slab 10 10000 6668 6 1 1) = 191154657182 :=
  total_step loc6668_611_8 loc6668_611_s8
private theorem loc6668_611_s9 : slab 10 10000 6668 6 1 1 9 = 202950027906384 := by decide +kernel
private theorem loc6668_611_10 : total 10 (slab 10 10000 6668 6 1 1) = 203141182563566 :=
  total_step loc6668_611_9 loc6668_611_s9
private theorem loc6668_611_s10 : slab 10 10000 6668 6 1 1 10 = 399820413670348 := by decide +kernel
private theorem loc6668_611_11 : total 11 (slab 10 10000 6668 6 1 1) = 602961596233914 :=
  total_step loc6668_611_10 loc6668_611_s10
private theorem loc6668_611_s11 : slab 10 10000 6668 6 1 1 11 = 1749115837364 := by decide +kernel
private theorem loc6668_611_12 : total 12 (slab 10 10000 6668 6 1 1) = 604710712071278 :=
  total_step loc6668_611_11 loc6668_611_s11
private theorem loc6668_611_s12 : slab 10 10000 6668 6 1 1 12 = 6018394590 := by decide +kernel
private theorem loc6668_611_13 : total 13 (slab 10 10000 6668 6 1 1) = 604716730465868 :=
  total_step loc6668_611_12 loc6668_611_s12
private theorem loc6668_611_s13 : slab 10 10000 6668 6 1 1 13 = 130903068 := by decide +kernel
private theorem loc6668_611_14 : total 14 (slab 10 10000 6668 6 1 1) = 604716861368936 :=
  total_step loc6668_611_13 loc6668_611_s13
private theorem loc6668_611_s14 : slab 10 10000 6668 6 1 1 14 = 8789234 := by decide +kernel
private theorem loc6668_611_15 : total 15 (slab 10 10000 6668 6 1 1) = 604716870158170 :=
  total_step loc6668_611_14 loc6668_611_s14
private theorem loc6668_611_s15 : slab 10 10000 6668 6 1 1 15 = 1089152 := by decide +kernel
private theorem loc6668_611_16 : total 16 (slab 10 10000 6668 6 1 1) = 604716871247322 :=
  total_step loc6668_611_15 loc6668_611_s15
private theorem loc6668_611_s16 : slab 10 10000 6668 6 1 1 16 = 194754 := by decide +kernel
private theorem loc6668_611_17 : total 17 (slab 10 10000 6668 6 1 1) = 604716871442076 :=
  total_step loc6668_611_16 loc6668_611_s16
private theorem loc6668_611_s17 : slab 10 10000 6668 6 1 1 17 = 44700 := by decide +kernel
private theorem loc6668_611_18 : total 18 (slab 10 10000 6668 6 1 1) = 604716871486776 :=
  total_step loc6668_611_17 loc6668_611_s17
private theorem loc6668_611_s18 : slab 10 10000 6668 6 1 1 18 = 12238 := by decide +kernel
private theorem loc6668_611_19 : total 19 (slab 10 10000 6668 6 1 1) = 604716871499014 :=
  total_step loc6668_611_18 loc6668_611_s18
private theorem loc6668_611_s19 : slab 10 10000 6668 6 1 1 19 = 3792 := by decide +kernel
private theorem loc6668_611_20 : total 20 (slab 10 10000 6668 6 1 1) = 604716871502806 :=
  total_step loc6668_611_19 loc6668_611_s19
private theorem loc6668_611_s20 : slab 10 10000 6668 6 1 1 20 = 1252 := by decide +kernel
private theorem loc6668_611_21 : total 21 (slab 10 10000 6668 6 1 1) = 604716871504058 :=
  total_step loc6668_611_20 loc6668_611_s20
private theorem loc6668_611_part : part 10 10000 6668 6 1 1 = 604716871504058 := loc6668_611_21
theorem loc6668_61 : units 10 10000 6668 6 1 = 606124690328140 := by
  rw [units,loc6668_610_part,loc6668_611_part]

end LJ.Exact
