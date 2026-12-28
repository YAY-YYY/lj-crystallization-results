import LJ.SquareCode

namespace LJ.Exact
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem fc30_0 : total 0 (fcSlab 52 3 0) = 0 := rfl
private theorem fc30_s0 : fcSlab 52 3 0 0 = 13006804 := by decide +kernel
private theorem fc30_1 : total 1 (fcSlab 52 3 0) = 13006804 :=
  total_step fc30_0 fc30_s0
private theorem fc30_s1 : fcSlab 52 3 0 1 = 14164883 := by decide +kernel
private theorem fc30_2 : total 2 (fcSlab 52 3 0) = 27171687 :=
  total_step fc30_1 fc30_s1
private theorem fc30_s2 : fcSlab 52 3 0 2 = 15447208 := by decide +kernel
private theorem fc30_3 : total 3 (fcSlab 52 3 0) = 42618895 :=
  total_step fc30_2 fc30_s2
private theorem fc30_s3 : fcSlab 52 3 0 3 = 16870112 := by decide +kernel
private theorem fc30_4 : total 4 (fcSlab 52 3 0) = 59489007 :=
  total_step fc30_3 fc30_s3
private theorem fc30_s4 : fcSlab 52 3 0 4 = 18451708 := by decide +kernel
private theorem fc30_5 : total 5 (fcSlab 52 3 0) = 77940715 :=
  total_step fc30_4 fc30_s4
private theorem fc30_s5 : fcSlab 52 3 0 5 = 20212913 := by decide +kernel
private theorem fc30_6 : total 6 (fcSlab 52 3 0) = 98153628 :=
  total_step fc30_5 fc30_s5
private theorem fc30_s6 : fcSlab 52 3 0 6 = 22178372 := by decide +kernel
private theorem fc30_7 : total 7 (fcSlab 52 3 0) = 120332000 :=
  total_step fc30_6 fc30_s6
private theorem fc30_s7 : fcSlab 52 3 0 7 = 24376916 := by decide +kernel
private theorem fc30_8 : total 8 (fcSlab 52 3 0) = 144708916 :=
  total_step fc30_7 fc30_s7
private theorem fc30_s8 : fcSlab 52 3 0 8 = 26841337 := by decide +kernel
private theorem fc30_9 : total 9 (fcSlab 52 3 0) = 171550253 :=
  total_step fc30_8 fc30_s8
private theorem fc30_s9 : fcSlab 52 3 0 9 = 29610155 := by decide +kernel
private theorem fc30_10 : total 10 (fcSlab 52 3 0) = 201160408 :=
  total_step fc30_9 fc30_s9
private theorem fc30_s10 : fcSlab 52 3 0 10 = 32728856 := by decide +kernel
private theorem fc30_11 : total 11 (fcSlab 52 3 0) = 233889264 :=
  total_step fc30_10 fc30_s10
private theorem fc30_s11 : fcSlab 52 3 0 11 = 36251406 := by decide +kernel
private theorem fc30_12 : total 12 (fcSlab 52 3 0) = 270140670 :=
  total_step fc30_11 fc30_s11
private theorem fc30_s12 : fcSlab 52 3 0 12 = 40240460 := by decide +kernel
private theorem fc30_13 : total 13 (fcSlab 52 3 0) = 310381130 :=
  total_step fc30_12 fc30_s12
private theorem fc30_s13 : fcSlab 52 3 0 13 = 44770777 := by decide +kernel
private theorem fc30_14 : total 14 (fcSlab 52 3 0) = 355151907 :=
  total_step fc30_13 fc30_s13
private theorem fc30_s14 : fcSlab 52 3 0 14 = 49932068 := by decide +kernel
private theorem fc30_15 : total 15 (fcSlab 52 3 0) = 405083975 :=
  total_step fc30_14 fc30_s14
private theorem fc30_s15 : fcSlab 52 3 0 15 = 55831291 := by decide +kernel
private theorem fc30_16 : total 16 (fcSlab 52 3 0) = 460915266 :=
  total_step fc30_15 fc30_s15
private theorem fc30_s16 : fcSlab 52 3 0 16 = 62596627 := by decide +kernel
private theorem fc30_17 : total 17 (fcSlab 52 3 0) = 523511893 :=
  total_step fc30_16 fc30_s16
private theorem fc30_s17 : fcSlab 52 3 0 17 = 70383389 := by decide +kernel
private theorem fc30_18 : total 18 (fcSlab 52 3 0) = 593895282 :=
  total_step fc30_17 fc30_s17
private theorem fc30_s18 : fcSlab 52 3 0 18 = 79380513 := by decide +kernel
private theorem fc30_19 : total 19 (fcSlab 52 3 0) = 673275795 :=
  total_step fc30_18 fc30_s18
private theorem fc30_s19 : fcSlab 52 3 0 19 = 89818659 := by decide +kernel
private theorem fc30_20 : total 20 (fcSlab 52 3 0) = 763094454 :=
  total_step fc30_19 fc30_s19
private theorem fc30_s20 : fcSlab 52 3 0 20 = 101981156 := by decide +kernel
private theorem fc30_21 : total 21 (fcSlab 52 3 0) = 865075610 :=
  total_step fc30_20 fc30_s20
private theorem fc30_s21 : fcSlab 52 3 0 21 = 116218221 := by decide +kernel
private theorem fc30_22 : total 22 (fcSlab 52 3 0) = 981293831 :=
  total_step fc30_21 fc30_s21
private theorem fc30_s22 : fcSlab 52 3 0 22 = 132966352 := by decide +kernel
private theorem fc30_23 : total 23 (fcSlab 52 3 0) = 1114260183 :=
  total_step fc30_22 fc30_s22
private theorem fc30_s23 : fcSlab 52 3 0 23 = 152772949 := by decide +kernel
private theorem fc30_24 : total 24 (fcSlab 52 3 0) = 1267033132 :=
  total_step fc30_23 fc30_s23
private theorem fc30_s24 : fcSlab 52 3 0 24 = 176329174 := by decide +kernel
private theorem fc30_25 : total 25 (fcSlab 52 3 0) = 1443362306 :=
  total_step fc30_24 fc30_s24
private theorem fc30_s25 : fcSlab 52 3 0 25 = 204515127 := by decide +kernel
private theorem fc30_26 : total 26 (fcSlab 52 3 0) = 1647877433 :=
  total_step fc30_25 fc30_s25
private theorem fc30_s26 : fcSlab 52 3 0 26 = 238462476 := by decide +kernel
private theorem fc30_27 : total 27 (fcSlab 52 3 0) = 1886339909 :=
  total_step fc30_26 fc30_s26
private theorem fc30_s27 : fcSlab 52 3 0 27 = 279638606 := by decide +kernel
private theorem fc30_28 : total 28 (fcSlab 52 3 0) = 2165978515 :=
  total_step fc30_27 fc30_s27
private theorem fc30_s28 : fcSlab 52 3 0 28 = 329964982 := by decide +kernel
private theorem fc30_29 : total 29 (fcSlab 52 3 0) = 2495943497 :=
  total_step fc30_28 fc30_s28
private theorem fc30_s29 : fcSlab 52 3 0 29 = 391987255 := by decide +kernel
private theorem fc30_30 : total 30 (fcSlab 52 3 0) = 2887930752 :=
  total_step fc30_29 fc30_s29
private theorem fc30_s30 : fcSlab 52 3 0 30 = 469116130 := by decide +kernel
private theorem fc30_31 : total 31 (fcSlab 52 3 0) = 3357046882 :=
  total_step fc30_30 fc30_s30
private theorem fc30_s31 : fcSlab 52 3 0 31 = 565981783 := by decide +kernel
private theorem fc30_32 : total 32 (fcSlab 52 3 0) = 3923028665 :=
  total_step fc30_31 fc30_s31
private theorem fc30_s32 : fcSlab 52 3 0 32 = 688956860 := by decide +kernel
private theorem fc30_33 : total 33 (fcSlab 52 3 0) = 4611985525 :=
  total_step fc30_32 fc30_s32
private theorem fc30_s33 : fcSlab 52 3 0 33 = 846949238 := by decide +kernel
private theorem fc30_34 : total 34 (fcSlab 52 3 0) = 5458934763 :=
  total_step fc30_33 fc30_s33
private theorem fc30_s34 : fcSlab 52 3 0 34 = 1052623071 := by decide +kernel
private theorem fc30_35 : total 35 (fcSlab 52 3 0) = 6511557834 :=
  total_step fc30_34 fc30_s34
private theorem fc30_s35 : fcSlab 52 3 0 35 = 1324323855 := by decide +kernel
private theorem fc30_36 : total 36 (fcSlab 52 3 0) = 7835881689 :=
  total_step fc30_35 fc30_s35
private theorem fc30_s36 : fcSlab 52 3 0 36 = 1689184028 := by decide +kernel
private theorem fc30_37 : total 37 (fcSlab 52 3 0) = 9525065717 :=
  total_step fc30_36 fc30_s36
private theorem fc30_s37 : fcSlab 52 3 0 37 = 2188282657 := by decide +kernel
private theorem fc30_38 : total 38 (fcSlab 52 3 0) = 11713348374 :=
  total_step fc30_37 fc30_s37
private theorem fc30_s38 : fcSlab 52 3 0 38 = 2885475274 := by decide +kernel
private theorem fc30_39 : total 39 (fcSlab 52 3 0) = 14598823648 :=
  total_step fc30_38 fc30_s38
private theorem fc30_s39 : fcSlab 52 3 0 39 = 3883036201 := by decide +kernel
private theorem fc30_40 : total 40 (fcSlab 52 3 0) = 18481859849 :=
  total_step fc30_39 fc30_s39
private theorem fc30_s40 : fcSlab 52 3 0 40 = 5350499595 := by decide +kernel
private theorem fc30_41 : total 41 (fcSlab 52 3 0) = 23832359444 :=
  total_step fc30_40 fc30_s40
private theorem fc30_s41 : fcSlab 52 3 0 41 = 7580311525 := by decide +kernel
private theorem fc30_42 : total 42 (fcSlab 52 3 0) = 31412670969 :=
  total_step fc30_41 fc30_s41
private theorem fc30_s42 : fcSlab 52 3 0 42 = 11101077074 := by decide +kernel
private theorem fc30_43 : total 43 (fcSlab 52 3 0) = 42513748043 :=
  total_step fc30_42 fc30_s42
private theorem fc30_s43 : fcSlab 52 3 0 43 = 16922943596 := by decide +kernel
private theorem fc30_44 : total 44 (fcSlab 52 3 0) = 59436691639 :=
  total_step fc30_43 fc30_s43
private theorem fc30_s44 : fcSlab 52 3 0 44 = 27110953044 := by decide +kernel
private theorem fc30_45 : total 45 (fcSlab 52 3 0) = 86547644683 :=
  total_step fc30_44 fc30_s44
private theorem fc30_s45 : fcSlab 52 3 0 45 = 46254450579 := by decide +kernel
private theorem fc30_46 : total 46 (fcSlab 52 3 0) = 132802095262 :=
  total_step fc30_45 fc30_s45
private theorem fc30_s46 : fcSlab 52 3 0 46 = 85697409778 := by decide +kernel
private theorem fc30_47 : total 47 (fcSlab 52 3 0) = 218499505040 :=
  total_step fc30_46 fc30_s46
private theorem fc30_s47 : fcSlab 52 3 0 47 = 177708933544 := by decide +kernel
private theorem fc30_48 : total 48 (fcSlab 52 3 0) = 396208438584 :=
  total_step fc30_47 fc30_s47
private theorem fc30_s48 : fcSlab 52 3 0 48 = 433869729864 := by decide +kernel
private theorem fc30_49 : total 49 (fcSlab 52 3 0) = 830078168448 :=
  total_step fc30_48 fc30_s48
private theorem fc30_s49 : fcSlab 52 3 0 49 = 1371410604336 := by decide +kernel
private theorem fc30_50 : total 50 (fcSlab 52 3 0) = 2201488772784 :=
  total_step fc30_49 fc30_s49
private theorem fc30_s50 : fcSlab 52 3 0 50 = 6982745806572 := by decide +kernel
private theorem fc30_51 : total 51 (fcSlab 52 3 0) = 9184234579356 :=
  total_step fc30_50 fc30_s50
private theorem fc30_s51 : fcSlab 52 3 0 51 = 143183873552388 := by decide +kernel
private theorem fc30_52 : total 52 (fcSlab 52 3 0) = 152368108131744 :=
  total_step fc30_51 fc30_s51
private theorem fc30_s52 : fcSlab 52 3 0 52 = 247076199311472 := by decide +kernel
private theorem fc30_53 : total 53 (fcSlab 52 3 0) = 399444307443216 :=
  total_step fc30_52 fc30_s52
private theorem fc30_s53 : fcSlab 52 3 0 53 = 143183873552388 := by decide +kernel
private theorem fc30_54 : total 54 (fcSlab 52 3 0) = 542628180995604 :=
  total_step fc30_53 fc30_s53
private theorem fc30_s54 : fcSlab 52 3 0 54 = 6982745806572 := by decide +kernel
private theorem fc30_55 : total 55 (fcSlab 52 3 0) = 549610926802176 :=
  total_step fc30_54 fc30_s54
private theorem fc30_s55 : fcSlab 52 3 0 55 = 1371410604336 := by decide +kernel
private theorem fc30_56 : total 56 (fcSlab 52 3 0) = 550982337406512 :=
  total_step fc30_55 fc30_s55
private theorem fc30_s56 : fcSlab 52 3 0 56 = 433869729864 := by decide +kernel
private theorem fc30_57 : total 57 (fcSlab 52 3 0) = 551416207136376 :=
  total_step fc30_56 fc30_s56
private theorem fc30_s57 : fcSlab 52 3 0 57 = 177708933544 := by decide +kernel
private theorem fc30_58 : total 58 (fcSlab 52 3 0) = 551593916069920 :=
  total_step fc30_57 fc30_s57
private theorem fc30_s58 : fcSlab 52 3 0 58 = 85697409778 := by decide +kernel
private theorem fc30_59 : total 59 (fcSlab 52 3 0) = 551679613479698 :=
  total_step fc30_58 fc30_s58
private theorem fc30_s59 : fcSlab 52 3 0 59 = 46254450579 := by decide +kernel
private theorem fc30_60 : total 60 (fcSlab 52 3 0) = 551725867930277 :=
  total_step fc30_59 fc30_s59
private theorem fc30_s60 : fcSlab 52 3 0 60 = 27110953044 := by decide +kernel
private theorem fc30_61 : total 61 (fcSlab 52 3 0) = 551752978883321 :=
  total_step fc30_60 fc30_s60
private theorem fc30_s61 : fcSlab 52 3 0 61 = 16922943596 := by decide +kernel
private theorem fc30_62 : total 62 (fcSlab 52 3 0) = 551769901826917 :=
  total_step fc30_61 fc30_s61
private theorem fc30_s62 : fcSlab 52 3 0 62 = 11101077074 := by decide +kernel
private theorem fc30_63 : total 63 (fcSlab 52 3 0) = 551781002903991 :=
  total_step fc30_62 fc30_s62
private theorem fc30_s63 : fcSlab 52 3 0 63 = 7580311525 := by decide +kernel
private theorem fc30_64 : total 64 (fcSlab 52 3 0) = 551788583215516 :=
  total_step fc30_63 fc30_s63
private theorem fc30_s64 : fcSlab 52 3 0 64 = 5350499595 := by decide +kernel
private theorem fc30_65 : total 65 (fcSlab 52 3 0) = 551793933715111 :=
  total_step fc30_64 fc30_s64
private theorem fc30_s65 : fcSlab 52 3 0 65 = 3883036201 := by decide +kernel
private theorem fc30_66 : total 66 (fcSlab 52 3 0) = 551797816751312 :=
  total_step fc30_65 fc30_s65
private theorem fc30_s66 : fcSlab 52 3 0 66 = 2885475274 := by decide +kernel
private theorem fc30_67 : total 67 (fcSlab 52 3 0) = 551800702226586 :=
  total_step fc30_66 fc30_s66
private theorem fc30_s67 : fcSlab 52 3 0 67 = 2188282657 := by decide +kernel
private theorem fc30_68 : total 68 (fcSlab 52 3 0) = 551802890509243 :=
  total_step fc30_67 fc30_s67
private theorem fc30_s68 : fcSlab 52 3 0 68 = 1689184028 := by decide +kernel
private theorem fc30_69 : total 69 (fcSlab 52 3 0) = 551804579693271 :=
  total_step fc30_68 fc30_s68
private theorem fc30_s69 : fcSlab 52 3 0 69 = 1324323855 := by decide +kernel
private theorem fc30_70 : total 70 (fcSlab 52 3 0) = 551805904017126 :=
  total_step fc30_69 fc30_s69
private theorem fc30_s70 : fcSlab 52 3 0 70 = 1052623071 := by decide +kernel
private theorem fc30_71 : total 71 (fcSlab 52 3 0) = 551806956640197 :=
  total_step fc30_70 fc30_s70
private theorem fc30_s71 : fcSlab 52 3 0 71 = 846949238 := by decide +kernel
private theorem fc30_72 : total 72 (fcSlab 52 3 0) = 551807803589435 :=
  total_step fc30_71 fc30_s71
private theorem fc30_s72 : fcSlab 52 3 0 72 = 688956860 := by decide +kernel
private theorem fc30_73 : total 73 (fcSlab 52 3 0) = 551808492546295 :=
  total_step fc30_72 fc30_s72
private theorem fc30_s73 : fcSlab 52 3 0 73 = 565981783 := by decide +kernel
private theorem fc30_74 : total 74 (fcSlab 52 3 0) = 551809058528078 :=
  total_step fc30_73 fc30_s73
private theorem fc30_s74 : fcSlab 52 3 0 74 = 469116130 := by decide +kernel
private theorem fc30_75 : total 75 (fcSlab 52 3 0) = 551809527644208 :=
  total_step fc30_74 fc30_s74
private theorem fc30_s75 : fcSlab 52 3 0 75 = 391987255 := by decide +kernel
private theorem fc30_76 : total 76 (fcSlab 52 3 0) = 551809919631463 :=
  total_step fc30_75 fc30_s75
private theorem fc30_s76 : fcSlab 52 3 0 76 = 329964982 := by decide +kernel
private theorem fc30_77 : total 77 (fcSlab 52 3 0) = 551810249596445 :=
  total_step fc30_76 fc30_s76
private theorem fc30_s77 : fcSlab 52 3 0 77 = 279638606 := by decide +kernel
private theorem fc30_78 : total 78 (fcSlab 52 3 0) = 551810529235051 :=
  total_step fc30_77 fc30_s77
private theorem fc30_s78 : fcSlab 52 3 0 78 = 238462476 := by decide +kernel
private theorem fc30_79 : total 79 (fcSlab 52 3 0) = 551810767697527 :=
  total_step fc30_78 fc30_s78
private theorem fc30_s79 : fcSlab 52 3 0 79 = 204515127 := by decide +kernel
private theorem fc30_80 : total 80 (fcSlab 52 3 0) = 551810972212654 :=
  total_step fc30_79 fc30_s79
private theorem fc30_s80 : fcSlab 52 3 0 80 = 176329174 := by decide +kernel
private theorem fc30_81 : total 81 (fcSlab 52 3 0) = 551811148541828 :=
  total_step fc30_80 fc30_s80
private theorem fc30_s81 : fcSlab 52 3 0 81 = 152772949 := by decide +kernel
private theorem fc30_82 : total 82 (fcSlab 52 3 0) = 551811301314777 :=
  total_step fc30_81 fc30_s81
private theorem fc30_s82 : fcSlab 52 3 0 82 = 132966352 := by decide +kernel
private theorem fc30_83 : total 83 (fcSlab 52 3 0) = 551811434281129 :=
  total_step fc30_82 fc30_s82
private theorem fc30_s83 : fcSlab 52 3 0 83 = 116218221 := by decide +kernel
private theorem fc30_84 : total 84 (fcSlab 52 3 0) = 551811550499350 :=
  total_step fc30_83 fc30_s83
private theorem fc30_s84 : fcSlab 52 3 0 84 = 101981156 := by decide +kernel
private theorem fc30_85 : total 85 (fcSlab 52 3 0) = 551811652480506 :=
  total_step fc30_84 fc30_s84
private theorem fc30_s85 : fcSlab 52 3 0 85 = 89818659 := by decide +kernel
private theorem fc30_86 : total 86 (fcSlab 52 3 0) = 551811742299165 :=
  total_step fc30_85 fc30_s85
private theorem fc30_s86 : fcSlab 52 3 0 86 = 79380513 := by decide +kernel
private theorem fc30_87 : total 87 (fcSlab 52 3 0) = 551811821679678 :=
  total_step fc30_86 fc30_s86
private theorem fc30_s87 : fcSlab 52 3 0 87 = 70383389 := by decide +kernel
private theorem fc30_88 : total 88 (fcSlab 52 3 0) = 551811892063067 :=
  total_step fc30_87 fc30_s87
private theorem fc30_s88 : fcSlab 52 3 0 88 = 62596627 := by decide +kernel
private theorem fc30_89 : total 89 (fcSlab 52 3 0) = 551811954659694 :=
  total_step fc30_88 fc30_s88
private theorem fc30_s89 : fcSlab 52 3 0 89 = 55831291 := by decide +kernel
private theorem fc30_90 : total 90 (fcSlab 52 3 0) = 551812010490985 :=
  total_step fc30_89 fc30_s89
private theorem fc30_s90 : fcSlab 52 3 0 90 = 49932068 := by decide +kernel
private theorem fc30_91 : total 91 (fcSlab 52 3 0) = 551812060423053 :=
  total_step fc30_90 fc30_s90
private theorem fc30_s91 : fcSlab 52 3 0 91 = 44770777 := by decide +kernel
private theorem fc30_92 : total 92 (fcSlab 52 3 0) = 551812105193830 :=
  total_step fc30_91 fc30_s91
private theorem fc30_s92 : fcSlab 52 3 0 92 = 40240460 := by decide +kernel
private theorem fc30_93 : total 93 (fcSlab 52 3 0) = 551812145434290 :=
  total_step fc30_92 fc30_s92
private theorem fc30_s93 : fcSlab 52 3 0 93 = 36251406 := by decide +kernel
private theorem fc30_94 : total 94 (fcSlab 52 3 0) = 551812181685696 :=
  total_step fc30_93 fc30_s93
private theorem fc30_s94 : fcSlab 52 3 0 94 = 32728856 := by decide +kernel
private theorem fc30_95 : total 95 (fcSlab 52 3 0) = 551812214414552 :=
  total_step fc30_94 fc30_s94
private theorem fc30_s95 : fcSlab 52 3 0 95 = 29610155 := by decide +kernel
private theorem fc30_96 : total 96 (fcSlab 52 3 0) = 551812244024707 :=
  total_step fc30_95 fc30_s95
private theorem fc30_s96 : fcSlab 52 3 0 96 = 26841337 := by decide +kernel
private theorem fc30_97 : total 97 (fcSlab 52 3 0) = 551812270866044 :=
  total_step fc30_96 fc30_s96
private theorem fc30_s97 : fcSlab 52 3 0 97 = 24376916 := by decide +kernel
private theorem fc30_98 : total 98 (fcSlab 52 3 0) = 551812295242960 :=
  total_step fc30_97 fc30_s97
private theorem fc30_s98 : fcSlab 52 3 0 98 = 22178372 := by decide +kernel
private theorem fc30_99 : total 99 (fcSlab 52 3 0) = 551812317421332 :=
  total_step fc30_98 fc30_s98
private theorem fc30_s99 : fcSlab 52 3 0 99 = 20212913 := by decide +kernel
private theorem fc30_100 : total 100 (fcSlab 52 3 0) = 551812337634245 :=
  total_step fc30_99 fc30_s99
private theorem fc30_s100 : fcSlab 52 3 0 100 = 18451708 := by decide +kernel
private theorem fc30_101 : total 101 (fcSlab 52 3 0) = 551812356085953 :=
  total_step fc30_100 fc30_s100
private theorem fc30_s101 : fcSlab 52 3 0 101 = 16870112 := by decide +kernel
private theorem fc30_102 : total 102 (fcSlab 52 3 0) = 551812372956065 :=
  total_step fc30_101 fc30_s101
private theorem fc30_s102 : fcSlab 52 3 0 102 = 15447208 := by decide +kernel
private theorem fc30_103 : total 103 (fcSlab 52 3 0) = 551812388403273 :=
  total_step fc30_102 fc30_s102
private theorem fc30_s103 : fcSlab 52 3 0 103 = 14164883 := by decide +kernel
private theorem fc30_104 : total 104 (fcSlab 52 3 0) = 551812402568156 :=
  total_step fc30_103 fc30_s103
private theorem fc30_s104 : fcSlab 52 3 0 104 = 13006804 := by decide +kernel
private theorem fc30_105 : total 105 (fcSlab 52 3 0) = 551812415574960 :=
  total_step fc30_104 fc30_s104
private theorem fc30_part : fcPart 52 3 0 = 551812415574960 := fc30_105
private theorem fc31_0 : total 0 (fcSlab 52 3 1) = 0 := rfl
private theorem fc31_s0 : fcSlab 52 3 1 0 = 13570412 := by decide +kernel
private theorem fc31_1 : total 1 (fcSlab 52 3 1) = 13570412 :=
  total_step fc31_0 fc31_s0
private theorem fc31_s1 : fcSlab 52 3 1 1 = 14788872 := by decide +kernel
private theorem fc31_2 : total 2 (fcSlab 52 3 1) = 28359284 :=
  total_step fc31_1 fc31_s1
private theorem fc31_s2 : fcSlab 52 3 1 2 = 16139275 := by decide +kernel
private theorem fc31_3 : total 3 (fcSlab 52 3 1) = 44498559 :=
  total_step fc31_2 fc31_s2
private theorem fc31_s3 : fcSlab 52 3 1 3 = 17638965 := by decide +kernel
private theorem fc31_4 : total 4 (fcSlab 52 3 1) = 62137524 :=
  total_step fc31_3 fc31_s3
private theorem fc31_s4 : fcSlab 52 3 1 4 = 19307447 := by decide +kernel
private theorem fc31_5 : total 5 (fcSlab 52 3 1) = 81444971 :=
  total_step fc31_4 fc31_s4
private theorem fc31_s5 : fcSlab 52 3 1 5 = 21167626 := by decide +kernel
private theorem fc31_6 : total 6 (fcSlab 52 3 1) = 102612597 :=
  total_step fc31_5 fc31_s5
private theorem fc31_s6 : fcSlab 52 3 1 6 = 23245660 := by decide +kernel
private theorem fc31_7 : total 7 (fcSlab 52 3 1) = 125858257 :=
  total_step fc31_6 fc31_s6
private theorem fc31_s7 : fcSlab 52 3 1 7 = 25572532 := by decide +kernel
private theorem fc31_8 : total 8 (fcSlab 52 3 1) = 151430789 :=
  total_step fc31_7 fc31_s7
private theorem fc31_s8 : fcSlab 52 3 1 8 = 28183643 := by decide +kernel
private theorem fc31_9 : total 9 (fcSlab 52 3 1) = 179614432 :=
  total_step fc31_8 fc31_s8
private theorem fc31_s9 : fcSlab 52 3 1 9 = 31121403 := by decide +kernel
private theorem fc31_10 : total 10 (fcSlab 52 3 1) = 210735835 :=
  total_step fc31_9 fc31_s9
private theorem fc31_s10 : fcSlab 52 3 1 10 = 34434804 := by decide +kernel
private theorem fc31_11 : total 11 (fcSlab 52 3 1) = 245170639 :=
  total_step fc31_10 fc31_s10
private theorem fc31_s11 : fcSlab 52 3 1 11 = 38181718 := by decide +kernel
private theorem fc31_12 : total 12 (fcSlab 52 3 1) = 283352357 :=
  total_step fc31_11 fc31_s11
private theorem fc31_s12 : fcSlab 52 3 1 12 = 42431139 := by decide +kernel
private theorem fc31_13 : total 13 (fcSlab 52 3 1) = 325783496 :=
  total_step fc31_12 fc31_s12
private theorem fc31_s13 : fcSlab 52 3 1 13 = 47264831 := by decide +kernel
private theorem fc31_14 : total 14 (fcSlab 52 3 1) = 373048327 :=
  total_step fc31_13 fc31_s13
private theorem fc31_s14 : fcSlab 52 3 1 14 = 52780416 := by decide +kernel
private theorem fc31_15 : total 15 (fcSlab 52 3 1) = 425828743 :=
  total_step fc31_14 fc31_s14
private theorem fc31_s15 : fcSlab 52 3 1 15 = 59094980 := by decide +kernel
private theorem fc31_16 : total 16 (fcSlab 52 3 1) = 484923723 :=
  total_step fc31_15 fc31_s15
private theorem fc31_s16 : fcSlab 52 3 1 16 = 66349513 := by decide +kernel
private theorem fc31_17 : total 17 (fcSlab 52 3 1) = 551273236 :=
  total_step fc31_16 fc31_s16
private theorem fc31_s17 : fcSlab 52 3 1 17 = 74715428 := by decide +kernel
private theorem fc31_18 : total 18 (fcSlab 52 3 1) = 625988664 :=
  total_step fc31_17 fc31_s17
private theorem fc31_s18 : fcSlab 52 3 1 18 = 84401376 := by decide +kernel
private theorem fc31_19 : total 19 (fcSlab 52 3 1) = 710390040 :=
  total_step fc31_18 fc31_s18
private theorem fc31_s19 : fcSlab 52 3 1 19 = 95662083 := by decide +kernel
private theorem fc31_20 : total 20 (fcSlab 52 3 1) = 806052123 :=
  total_step fc31_19 fc31_s19
private theorem fc31_s20 : fcSlab 52 3 1 20 = 108812975 := by decide +kernel
private theorem fc31_21 : total 21 (fcSlab 52 3 1) = 914865098 :=
  total_step fc31_20 fc31_s20
private theorem fc31_s21 : fcSlab 52 3 1 21 = 124244684 := by decide +kernel
private theorem fc31_22 : total 22 (fcSlab 52 3 1) = 1039109782 :=
  total_step fc31_21 fc31_s21
private theorem fc31_s22 : fcSlab 52 3 1 22 = 142445571 := by decide +kernel
private theorem fc31_23 : total 23 (fcSlab 52 3 1) = 1181555353 :=
  total_step fc31_22 fc31_s22
private theorem fc31_s23 : fcSlab 52 3 1 23 = 164029603 := by decide +kernel
private theorem fc31_24 : total 24 (fcSlab 52 3 1) = 1345584956 :=
  total_step fc31_23 fc31_s23
private theorem fc31_s24 : fcSlab 52 3 1 24 = 189776588 := by decide +kernel
private theorem fc31_25 : total 25 (fcSlab 52 3 1) = 1535361544 :=
  total_step fc31_24 fc31_s24
private theorem fc31_s25 : fcSlab 52 3 1 25 = 220683086 := by decide +kernel
private theorem fc31_26 : total 26 (fcSlab 52 3 1) = 1756044630 :=
  total_step fc31_25 fc31_s25
private theorem fc31_s26 : fcSlab 52 3 1 26 = 258035994 := by decide +kernel
private theorem fc31_27 : total 27 (fcSlab 52 3 1) = 2014080624 :=
  total_step fc31_26 fc31_s26
private theorem fc31_s27 : fcSlab 52 3 1 27 = 303512635 := by decide +kernel
private theorem fc31_28 : total 28 (fcSlab 52 3 1) = 2317593259 :=
  total_step fc31_27 fc31_s27
private theorem fc31_s28 : fcSlab 52 3 1 28 = 359321379 := by decide +kernel
private theorem fc31_29 : total 29 (fcSlab 52 3 1) = 2676914638 :=
  total_step fc31_28 fc31_s28
private theorem fc31_s29 : fcSlab 52 3 1 29 = 428404265 := by decide +kernel
private theorem fc31_30 : total 30 (fcSlab 52 3 1) = 3105318903 :=
  total_step fc31_29 fc31_s29
private theorem fc31_s30 : fcSlab 52 3 1 30 = 514728488 := by decide +kernel
private theorem fc31_31 : total 31 (fcSlab 52 3 1) = 3620047391 :=
  total_step fc31_30 fc31_s30
private theorem fc31_s31 : fcSlab 52 3 1 31 = 623716200 := by decide +kernel
private theorem fc31_32 : total 32 (fcSlab 52 3 1) = 4243763591 :=
  total_step fc31_31 fc31_s31
private theorem fc31_s32 : fcSlab 52 3 1 32 = 762886392 := by decide +kernel
private theorem fc31_33 : total 33 (fcSlab 52 3 1) = 5006649983 :=
  total_step fc31_32 fc31_s32
private theorem fc31_s33 : fcSlab 52 3 1 33 = 942837606 := by decide +kernel
private theorem fc31_34 : total 34 (fcSlab 52 3 1) = 5949487589 :=
  total_step fc31_33 fc31_s33
private theorem fc31_s34 : fcSlab 52 3 1 34 = 1178773654 := by decide +kernel
private theorem fc31_35 : total 35 (fcSlab 52 3 1) = 7128261243 :=
  total_step fc31_34 fc31_s34
private theorem fc31_s35 : fcSlab 52 3 1 35 = 1492943894 := by decide +kernel
private theorem fc31_36 : total 36 (fcSlab 52 3 1) = 8621205137 :=
  total_step fc31_35 fc31_s35
private theorem fc31_s36 : fcSlab 52 3 1 36 = 1918630894 := by decide +kernel
private theorem fc31_37 : total 37 (fcSlab 52 3 1) = 10539836031 :=
  total_step fc31_36 fc31_s36
private theorem fc31_s37 : fcSlab 52 3 1 37 = 2506872152 := by decide +kernel
private theorem fc31_38 : total 38 (fcSlab 52 3 1) = 13046708183 :=
  total_step fc31_37 fc31_s37
private theorem fc31_s38 : fcSlab 52 3 1 38 = 3338157763 := by decide +kernel
private theorem fc31_39 : total 39 (fcSlab 52 3 1) = 16384865946 :=
  total_step fc31_38 fc31_s38
private theorem fc31_s39 : fcSlab 52 3 1 39 = 4543560675 := by decide +kernel
private theorem fc31_40 : total 40 (fcSlab 52 3 1) = 20928426621 :=
  total_step fc31_39 fc31_s39
private theorem fc31_s40 : fcSlab 52 3 1 40 = 6344553046 := by decide +kernel
private theorem fc31_41 : total 41 (fcSlab 52 3 1) = 27272979667 :=
  total_step fc31_40 fc31_s40
private theorem fc31_s41 : fcSlab 52 3 1 41 = 9131825719 := by decide +kernel
private theorem fc31_42 : total 42 (fcSlab 52 3 1) = 36404805386 :=
  total_step fc31_41 fc31_s41
private theorem fc31_s42 : fcSlab 52 3 1 42 = 13630568389 := by decide +kernel
private theorem fc31_43 : total 43 (fcSlab 52 3 1) = 50035373775 :=
  total_step fc31_42 fc31_s42
private theorem fc31_s43 : fcSlab 52 3 1 43 = 21271690480 := by decide +kernel
private theorem fc31_44 : total 44 (fcSlab 52 3 1) = 71307064255 :=
  total_step fc31_43 fc31_s43
private theorem fc31_s44 : fcSlab 52 3 1 44 = 35097975115 := by decide +kernel
private theorem fc31_45 : total 45 (fcSlab 52 3 1) = 106405039370 :=
  total_step fc31_44 fc31_s44
private theorem fc31_s45 : fcSlab 52 3 1 45 = 62216738276 := by decide +kernel
private theorem fc31_46 : total 46 (fcSlab 52 3 1) = 168621777646 :=
  total_step fc31_45 fc31_s45
private theorem fc31_s46 : fcSlab 52 3 1 46 = 121375575868 := by decide +kernel
private theorem fc31_47 : total 47 (fcSlab 52 3 1) = 289997353514 :=
  total_step fc31_46 fc31_s46
private theorem fc31_s47 : fcSlab 52 3 1 47 = 270859723927 := by decide +kernel
private theorem fc31_48 : total 48 (fcSlab 52 3 1) = 560857077441 :=
  total_step fc31_47 fc31_s47
private theorem fc31_s48 : fcSlab 52 3 1 48 = 740154332006 := by decide +kernel
private theorem fc31_49 : total 49 (fcSlab 52 3 1) = 1301011409447 :=
  total_step fc31_48 fc31_s48
private theorem fc31_s49 : fcSlab 52 3 1 49 = 2841077906296 := by decide +kernel
private theorem fc31_50 : total 50 (fcSlab 52 3 1) = 4142089315743 :=
  total_step fc31_49 fc31_s49
private theorem fc31_s50 : fcSlab 52 3 1 50 = 21105372897218 := by decide +kernel
private theorem fc31_51 : total 51 (fcSlab 52 3 1) = 25247462212961 :=
  total_step fc31_50 fc31_s50
private theorem fc31_s51 : fcSlab 52 3 1 51 = 421541389979444 := by decide +kernel
private theorem fc31_52 : total 52 (fcSlab 52 3 1) = 446788852192405 :=
  total_step fc31_51 fc31_s51
private theorem fc31_s52 : fcSlab 52 3 1 52 = 421541389979444 := by decide +kernel
private theorem fc31_53 : total 53 (fcSlab 52 3 1) = 868330242171849 :=
  total_step fc31_52 fc31_s52
private theorem fc31_s53 : fcSlab 52 3 1 53 = 21105372897218 := by decide +kernel
private theorem fc31_54 : total 54 (fcSlab 52 3 1) = 889435615069067 :=
  total_step fc31_53 fc31_s53
private theorem fc31_s54 : fcSlab 52 3 1 54 = 2841077906296 := by decide +kernel
private theorem fc31_55 : total 55 (fcSlab 52 3 1) = 892276692975363 :=
  total_step fc31_54 fc31_s54
private theorem fc31_s55 : fcSlab 52 3 1 55 = 740154332006 := by decide +kernel
private theorem fc31_56 : total 56 (fcSlab 52 3 1) = 893016847307369 :=
  total_step fc31_55 fc31_s55
private theorem fc31_s56 : fcSlab 52 3 1 56 = 270859723927 := by decide +kernel
private theorem fc31_57 : total 57 (fcSlab 52 3 1) = 893287707031296 :=
  total_step fc31_56 fc31_s56
private theorem fc31_s57 : fcSlab 52 3 1 57 = 121375575868 := by decide +kernel
private theorem fc31_58 : total 58 (fcSlab 52 3 1) = 893409082607164 :=
  total_step fc31_57 fc31_s57
private theorem fc31_s58 : fcSlab 52 3 1 58 = 62216738276 := by decide +kernel
private theorem fc31_59 : total 59 (fcSlab 52 3 1) = 893471299345440 :=
  total_step fc31_58 fc31_s58
private theorem fc31_s59 : fcSlab 52 3 1 59 = 35097975115 := by decide +kernel
private theorem fc31_60 : total 60 (fcSlab 52 3 1) = 893506397320555 :=
  total_step fc31_59 fc31_s59
private theorem fc31_s60 : fcSlab 52 3 1 60 = 21271690480 := by decide +kernel
private theorem fc31_61 : total 61 (fcSlab 52 3 1) = 893527669011035 :=
  total_step fc31_60 fc31_s60
private theorem fc31_s61 : fcSlab 52 3 1 61 = 13630568389 := by decide +kernel
private theorem fc31_62 : total 62 (fcSlab 52 3 1) = 893541299579424 :=
  total_step fc31_61 fc31_s61
private theorem fc31_s62 : fcSlab 52 3 1 62 = 9131825719 := by decide +kernel
private theorem fc31_63 : total 63 (fcSlab 52 3 1) = 893550431405143 :=
  total_step fc31_62 fc31_s62
private theorem fc31_s63 : fcSlab 52 3 1 63 = 6344553046 := by decide +kernel
private theorem fc31_64 : total 64 (fcSlab 52 3 1) = 893556775958189 :=
  total_step fc31_63 fc31_s63
private theorem fc31_s64 : fcSlab 52 3 1 64 = 4543560675 := by decide +kernel
private theorem fc31_65 : total 65 (fcSlab 52 3 1) = 893561319518864 :=
  total_step fc31_64 fc31_s64
private theorem fc31_s65 : fcSlab 52 3 1 65 = 3338157763 := by decide +kernel
private theorem fc31_66 : total 66 (fcSlab 52 3 1) = 893564657676627 :=
  total_step fc31_65 fc31_s65
private theorem fc31_s66 : fcSlab 52 3 1 66 = 2506872152 := by decide +kernel
private theorem fc31_67 : total 67 (fcSlab 52 3 1) = 893567164548779 :=
  total_step fc31_66 fc31_s66
private theorem fc31_s67 : fcSlab 52 3 1 67 = 1918630894 := by decide +kernel
private theorem fc31_68 : total 68 (fcSlab 52 3 1) = 893569083179673 :=
  total_step fc31_67 fc31_s67
private theorem fc31_s68 : fcSlab 52 3 1 68 = 1492943894 := by decide +kernel
private theorem fc31_69 : total 69 (fcSlab 52 3 1) = 893570576123567 :=
  total_step fc31_68 fc31_s68
private theorem fc31_s69 : fcSlab 52 3 1 69 = 1178773654 := by decide +kernel
private theorem fc31_70 : total 70 (fcSlab 52 3 1) = 893571754897221 :=
  total_step fc31_69 fc31_s69
private theorem fc31_s70 : fcSlab 52 3 1 70 = 942837606 := by decide +kernel
private theorem fc31_71 : total 71 (fcSlab 52 3 1) = 893572697734827 :=
  total_step fc31_70 fc31_s70
private theorem fc31_s71 : fcSlab 52 3 1 71 = 762886392 := by decide +kernel
private theorem fc31_72 : total 72 (fcSlab 52 3 1) = 893573460621219 :=
  total_step fc31_71 fc31_s71
private theorem fc31_s72 : fcSlab 52 3 1 72 = 623716200 := by decide +kernel
private theorem fc31_73 : total 73 (fcSlab 52 3 1) = 893574084337419 :=
  total_step fc31_72 fc31_s72
private theorem fc31_s73 : fcSlab 52 3 1 73 = 514728488 := by decide +kernel
private theorem fc31_74 : total 74 (fcSlab 52 3 1) = 893574599065907 :=
  total_step fc31_73 fc31_s73
private theorem fc31_s74 : fcSlab 52 3 1 74 = 428404265 := by decide +kernel
private theorem fc31_75 : total 75 (fcSlab 52 3 1) = 893575027470172 :=
  total_step fc31_74 fc31_s74
private theorem fc31_s75 : fcSlab 52 3 1 75 = 359321379 := by decide +kernel
private theorem fc31_76 : total 76 (fcSlab 52 3 1) = 893575386791551 :=
  total_step fc31_75 fc31_s75
private theorem fc31_s76 : fcSlab 52 3 1 76 = 303512635 := by decide +kernel
private theorem fc31_77 : total 77 (fcSlab 52 3 1) = 893575690304186 :=
  total_step fc31_76 fc31_s76
private theorem fc31_s77 : fcSlab 52 3 1 77 = 258035994 := by decide +kernel
private theorem fc31_78 : total 78 (fcSlab 52 3 1) = 893575948340180 :=
  total_step fc31_77 fc31_s77
private theorem fc31_s78 : fcSlab 52 3 1 78 = 220683086 := by decide +kernel
private theorem fc31_79 : total 79 (fcSlab 52 3 1) = 893576169023266 :=
  total_step fc31_78 fc31_s78
private theorem fc31_s79 : fcSlab 52 3 1 79 = 189776588 := by decide +kernel
private theorem fc31_80 : total 80 (fcSlab 52 3 1) = 893576358799854 :=
  total_step fc31_79 fc31_s79
private theorem fc31_s80 : fcSlab 52 3 1 80 = 164029603 := by decide +kernel
private theorem fc31_81 : total 81 (fcSlab 52 3 1) = 893576522829457 :=
  total_step fc31_80 fc31_s80
private theorem fc31_s81 : fcSlab 52 3 1 81 = 142445571 := by decide +kernel
private theorem fc31_82 : total 82 (fcSlab 52 3 1) = 893576665275028 :=
  total_step fc31_81 fc31_s81
private theorem fc31_s82 : fcSlab 52 3 1 82 = 124244684 := by decide +kernel
private theorem fc31_83 : total 83 (fcSlab 52 3 1) = 893576789519712 :=
  total_step fc31_82 fc31_s82
private theorem fc31_s83 : fcSlab 52 3 1 83 = 108812975 := by decide +kernel
private theorem fc31_84 : total 84 (fcSlab 52 3 1) = 893576898332687 :=
  total_step fc31_83 fc31_s83
private theorem fc31_s84 : fcSlab 52 3 1 84 = 95662083 := by decide +kernel
private theorem fc31_85 : total 85 (fcSlab 52 3 1) = 893576993994770 :=
  total_step fc31_84 fc31_s84
private theorem fc31_s85 : fcSlab 52 3 1 85 = 84401376 := by decide +kernel
private theorem fc31_86 : total 86 (fcSlab 52 3 1) = 893577078396146 :=
  total_step fc31_85 fc31_s85
private theorem fc31_s86 : fcSlab 52 3 1 86 = 74715428 := by decide +kernel
private theorem fc31_87 : total 87 (fcSlab 52 3 1) = 893577153111574 :=
  total_step fc31_86 fc31_s86
private theorem fc31_s87 : fcSlab 52 3 1 87 = 66349513 := by decide +kernel
private theorem fc31_88 : total 88 (fcSlab 52 3 1) = 893577219461087 :=
  total_step fc31_87 fc31_s87
private theorem fc31_s88 : fcSlab 52 3 1 88 = 59094980 := by decide +kernel
private theorem fc31_89 : total 89 (fcSlab 52 3 1) = 893577278556067 :=
  total_step fc31_88 fc31_s88
private theorem fc31_s89 : fcSlab 52 3 1 89 = 52780416 := by decide +kernel
private theorem fc31_90 : total 90 (fcSlab 52 3 1) = 893577331336483 :=
  total_step fc31_89 fc31_s89
private theorem fc31_s90 : fcSlab 52 3 1 90 = 47264831 := by decide +kernel
private theorem fc31_91 : total 91 (fcSlab 52 3 1) = 893577378601314 :=
  total_step fc31_90 fc31_s90
private theorem fc31_s91 : fcSlab 52 3 1 91 = 42431139 := by decide +kernel
private theorem fc31_92 : total 92 (fcSlab 52 3 1) = 893577421032453 :=
  total_step fc31_91 fc31_s91
private theorem fc31_s92 : fcSlab 52 3 1 92 = 38181718 := by decide +kernel
private theorem fc31_93 : total 93 (fcSlab 52 3 1) = 893577459214171 :=
  total_step fc31_92 fc31_s92
private theorem fc31_s93 : fcSlab 52 3 1 93 = 34434804 := by decide +kernel
private theorem fc31_94 : total 94 (fcSlab 52 3 1) = 893577493648975 :=
  total_step fc31_93 fc31_s93
private theorem fc31_s94 : fcSlab 52 3 1 94 = 31121403 := by decide +kernel
private theorem fc31_95 : total 95 (fcSlab 52 3 1) = 893577524770378 :=
  total_step fc31_94 fc31_s94
private theorem fc31_s95 : fcSlab 52 3 1 95 = 28183643 := by decide +kernel
private theorem fc31_96 : total 96 (fcSlab 52 3 1) = 893577552954021 :=
  total_step fc31_95 fc31_s95
private theorem fc31_s96 : fcSlab 52 3 1 96 = 25572532 := by decide +kernel
private theorem fc31_97 : total 97 (fcSlab 52 3 1) = 893577578526553 :=
  total_step fc31_96 fc31_s96
private theorem fc31_s97 : fcSlab 52 3 1 97 = 23245660 := by decide +kernel
private theorem fc31_98 : total 98 (fcSlab 52 3 1) = 893577601772213 :=
  total_step fc31_97 fc31_s97
private theorem fc31_s98 : fcSlab 52 3 1 98 = 21167626 := by decide +kernel
private theorem fc31_99 : total 99 (fcSlab 52 3 1) = 893577622939839 :=
  total_step fc31_98 fc31_s98
private theorem fc31_s99 : fcSlab 52 3 1 99 = 19307447 := by decide +kernel
private theorem fc31_100 : total 100 (fcSlab 52 3 1) = 893577642247286 :=
  total_step fc31_99 fc31_s99
private theorem fc31_s100 : fcSlab 52 3 1 100 = 17638965 := by decide +kernel
private theorem fc31_101 : total 101 (fcSlab 52 3 1) = 893577659886251 :=
  total_step fc31_100 fc31_s100
private theorem fc31_s101 : fcSlab 52 3 1 101 = 16139275 := by decide +kernel
private theorem fc31_102 : total 102 (fcSlab 52 3 1) = 893577676025526 :=
  total_step fc31_101 fc31_s101
private theorem fc31_s102 : fcSlab 52 3 1 102 = 14788872 := by decide +kernel
private theorem fc31_103 : total 103 (fcSlab 52 3 1) = 893577690814398 :=
  total_step fc31_102 fc31_s102
private theorem fc31_s103 : fcSlab 52 3 1 103 = 13570412 := by decide +kernel
private theorem fc31_104 : total 104 (fcSlab 52 3 1) = 893577704384810 :=
  total_step fc31_103 fc31_s103
private theorem fc31_s104 : fcSlab 52 3 1 104 = 12469148 := by decide +kernel
private theorem fc31_105 : total 105 (fcSlab 52 3 1) = 893577716853958 :=
  total_step fc31_104 fc31_s104
private theorem fc31_part : fcPart 52 3 1 = 893577716853958 := fc31_105
theorem fc3 : fcUnits 52 3 = 1445390132428918 := by rw [fcUnits,fc30_part,fc31_part]

end LJ.Exact
