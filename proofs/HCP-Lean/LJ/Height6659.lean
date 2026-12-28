import LJ.Step

namespace LJ.Exact
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem loc6659_300_0 : total 0 (slab 28 10000 6659 3 0 0) = 0 := rfl
private theorem loc6659_300_s0 : slab 28 10000 6659 3 0 0 0 = 230563725 := by decide +kernel
private theorem loc6659_300_1 : total 1 (slab 28 10000 6659 3 0 0) = 230563725 :=
  total_step loc6659_300_0 loc6659_300_s0
private theorem loc6659_300_s1 : slab 28 10000 6659 3 0 0 1 = 271984749 := by decide +kernel
private theorem loc6659_300_2 : total 2 (slab 28 10000 6659 3 0 0) = 502548474 :=
  total_step loc6659_300_1 loc6659_300_s1
private theorem loc6659_300_s2 : slab 28 10000 6659 3 0 0 2 = 322306988 := by decide +kernel
private theorem loc6659_300_3 : total 3 (slab 28 10000 6659 3 0 0) = 824855462 :=
  total_step loc6659_300_2 loc6659_300_s2
private theorem loc6659_300_s3 : slab 28 10000 6659 3 0 0 3 = 383814126 := by decide +kernel
private theorem loc6659_300_4 : total 4 (slab 28 10000 6659 3 0 0) = 1208669588 :=
  total_step loc6659_300_3 loc6659_300_s3
private theorem loc6659_300_s4 : slab 28 10000 6659 3 0 0 4 = 459492659 := by decide +kernel
private theorem loc6659_300_5 : total 5 (slab 28 10000 6659 3 0 0) = 1668162247 :=
  total_step loc6659_300_4 loc6659_300_s4
private theorem loc6659_300_s5 : slab 28 10000 6659 3 0 0 5 = 553290192 := by decide +kernel
private theorem loc6659_300_6 : total 6 (slab 28 10000 6659 3 0 0) = 2221452439 :=
  total_step loc6659_300_5 loc6659_300_s5
private theorem loc6659_300_s6 : slab 28 10000 6659 3 0 0 6 = 670488481 := by decide +kernel
private theorem loc6659_300_7 : total 7 (slab 28 10000 6659 3 0 0) = 2891940920 :=
  total_step loc6659_300_6 loc6659_300_s6
private theorem loc6659_300_s7 : slab 28 10000 6659 3 0 0 7 = 818246037 := by decide +kernel
private theorem loc6659_300_8 : total 8 (slab 28 10000 6659 3 0 0) = 3710186957 :=
  total_step loc6659_300_7 loc6659_300_s7
private theorem loc6659_300_s8 : slab 28 10000 6659 3 0 0 8 = 1006404808 := by decide +kernel
private theorem loc6659_300_9 : total 9 (slab 28 10000 6659 3 0 0) = 4716591765 :=
  total_step loc6659_300_8 loc6659_300_s8
private theorem loc6659_300_s9 : slab 28 10000 6659 3 0 0 9 = 1248709190 := by decide +kernel
private theorem loc6659_300_10 : total 10 (slab 28 10000 6659 3 0 0) = 5965300955 :=
  total_step loc6659_300_9 loc6659_300_s9
private theorem loc6659_300_s10 : slab 28 10000 6659 3 0 0 10 = 1564685489 := by decide +kernel
private theorem loc6659_300_11 : total 11 (slab 28 10000 6659 3 0 0) = 7529986444 :=
  total_step loc6659_300_10 loc6659_300_s10
private theorem loc6659_300_s11 : slab 28 10000 6659 3 0 0 11 = 1982605117 := by decide +kernel
private theorem loc6659_300_12 : total 12 (slab 28 10000 6659 3 0 0) = 9512591561 :=
  total_step loc6659_300_11 loc6659_300_s11
private theorem loc6659_300_s12 : slab 28 10000 6659 3 0 0 12 = 2544271361 := by decide +kernel
private theorem loc6659_300_13 : total 13 (slab 28 10000 6659 3 0 0) = 12056862922 :=
  total_step loc6659_300_12 loc6659_300_s12
private theorem loc6659_300_s13 : slab 28 10000 6659 3 0 0 13 = 3312964735 := by decide +kernel
private theorem loc6659_300_14 : total 14 (slab 28 10000 6659 3 0 0) = 15369827657 :=
  total_step loc6659_300_13 loc6659_300_s13
private theorem loc6659_300_s14 : slab 28 10000 6659 3 0 0 14 = 4387043222 := by decide +kernel
private theorem loc6659_300_15 : total 15 (slab 28 10000 6659 3 0 0) = 19756870879 :=
  total_step loc6659_300_14 loc6659_300_s14
private theorem loc6659_300_s15 : slab 28 10000 6659 3 0 0 15 = 5924042325 := by decide +kernel
private theorem loc6659_300_16 : total 16 (slab 28 10000 6659 3 0 0) = 25680913204 :=
  total_step loc6659_300_15 loc6659_300_s15
private theorem loc6659_300_s16 : slab 28 10000 6659 3 0 0 16 = 8185104403 := by decide +kernel
private theorem loc6659_300_17 : total 17 (slab 28 10000 6659 3 0 0) = 33866017607 :=
  total_step loc6659_300_16 loc6659_300_s16
private theorem loc6659_300_s17 : slab 28 10000 6659 3 0 0 17 = 11620709919 := by decide +kernel
private theorem loc6659_300_18 : total 18 (slab 28 10000 6659 3 0 0) = 45486727526 :=
  total_step loc6659_300_17 loc6659_300_s17
private theorem loc6659_300_s18 : slab 28 10000 6659 3 0 0 18 = 17045133072 := by decide +kernel
private theorem loc6659_300_19 : total 19 (slab 28 10000 6659 3 0 0) = 62531860598 :=
  total_step loc6659_300_18 loc6659_300_s18
private theorem loc6659_300_s19 : slab 28 10000 6659 3 0 0 19 = 26014455631 := by decide +kernel
private theorem loc6659_300_20 : total 20 (slab 28 10000 6659 3 0 0) = 88546316229 :=
  total_step loc6659_300_19 loc6659_300_s19
private theorem loc6659_300_s20 : slab 28 10000 6659 3 0 0 20 = 41709808960 := by decide +kernel
private theorem loc6659_300_21 : total 21 (slab 28 10000 6659 3 0 0) = 130256125189 :=
  total_step loc6659_300_20 loc6659_300_s20
private theorem loc6659_300_s21 : slab 28 10000 6659 3 0 0 21 = 71200981203 := by decide +kernel
private theorem loc6659_300_22 : total 22 (slab 28 10000 6659 3 0 0) = 201457106392 :=
  total_step loc6659_300_21 loc6659_300_s21
private theorem loc6659_300_s22 : slab 28 10000 6659 3 0 0 22 = 131963206527 := by decide +kernel
private theorem loc6659_300_23 : total 23 (slab 28 10000 6659 3 0 0) = 333420312919 :=
  total_step loc6659_300_22 loc6659_300_s22
private theorem loc6659_300_s23 : slab 28 10000 6659 3 0 0 23 = 273707968750 := by decide +kernel
private theorem loc6659_300_24 : total 24 (slab 28 10000 6659 3 0 0) = 607128281669 :=
  total_step loc6659_300_23 loc6659_300_s23
private theorem loc6659_300_s24 : slab 28 10000 6659 3 0 0 24 = 668393606809 := by decide +kernel
private theorem loc6659_300_25 : total 25 (slab 28 10000 6659 3 0 0) = 1275521888478 :=
  total_step loc6659_300_24 loc6659_300_s24
private theorem loc6659_300_s25 : slab 28 10000 6659 3 0 0 25 = 2116864853814 := by decide +kernel
private theorem loc6659_300_26 : total 26 (slab 28 10000 6659 3 0 0) = 3392386742292 :=
  total_step loc6659_300_25 loc6659_300_s25
private theorem loc6659_300_s26 : slab 28 10000 6659 3 0 0 26 = 11090851523207 := by decide +kernel
private theorem loc6659_300_27 : total 27 (slab 28 10000 6659 3 0 0) = 14483238265499 :=
  total_step loc6659_300_26 loc6659_300_s26
private theorem loc6659_300_s27 : slab 28 10000 6659 3 0 0 27 = 219691861559674 := by decide +kernel
private theorem loc6659_300_28 : total 28 (slab 28 10000 6659 3 0 0) = 234175099825173 :=
  total_step loc6659_300_27 loc6659_300_s27
private theorem loc6659_300_s28 : slab 28 10000 6659 3 0 0 28 = 224635121461220 := by decide +kernel
private theorem loc6659_300_29 : total 29 (slab 28 10000 6659 3 0 0) = 458810221286393 :=
  total_step loc6659_300_28 loc6659_300_s28
private theorem loc6659_300_s29 : slab 28 10000 6659 3 0 0 29 = 219691861559674 := by decide +kernel
private theorem loc6659_300_30 : total 30 (slab 28 10000 6659 3 0 0) = 678502082846067 :=
  total_step loc6659_300_29 loc6659_300_s29
private theorem loc6659_300_s30 : slab 28 10000 6659 3 0 0 30 = 11090851523207 := by decide +kernel
private theorem loc6659_300_31 : total 31 (slab 28 10000 6659 3 0 0) = 689592934369274 :=
  total_step loc6659_300_30 loc6659_300_s30
private theorem loc6659_300_s31 : slab 28 10000 6659 3 0 0 31 = 2116864853814 := by decide +kernel
private theorem loc6659_300_32 : total 32 (slab 28 10000 6659 3 0 0) = 691709799223088 :=
  total_step loc6659_300_31 loc6659_300_s31
private theorem loc6659_300_s32 : slab 28 10000 6659 3 0 0 32 = 668393606809 := by decide +kernel
private theorem loc6659_300_33 : total 33 (slab 28 10000 6659 3 0 0) = 692378192829897 :=
  total_step loc6659_300_32 loc6659_300_s32
private theorem loc6659_300_s33 : slab 28 10000 6659 3 0 0 33 = 273707968750 := by decide +kernel
private theorem loc6659_300_34 : total 34 (slab 28 10000 6659 3 0 0) = 692651900798647 :=
  total_step loc6659_300_33 loc6659_300_s33
private theorem loc6659_300_s34 : slab 28 10000 6659 3 0 0 34 = 131963206527 := by decide +kernel
private theorem loc6659_300_35 : total 35 (slab 28 10000 6659 3 0 0) = 692783864005174 :=
  total_step loc6659_300_34 loc6659_300_s34
private theorem loc6659_300_s35 : slab 28 10000 6659 3 0 0 35 = 71200981203 := by decide +kernel
private theorem loc6659_300_36 : total 36 (slab 28 10000 6659 3 0 0) = 692855064986377 :=
  total_step loc6659_300_35 loc6659_300_s35
private theorem loc6659_300_s36 : slab 28 10000 6659 3 0 0 36 = 41709808960 := by decide +kernel
private theorem loc6659_300_37 : total 37 (slab 28 10000 6659 3 0 0) = 692896774795337 :=
  total_step loc6659_300_36 loc6659_300_s36
private theorem loc6659_300_s37 : slab 28 10000 6659 3 0 0 37 = 26014455631 := by decide +kernel
private theorem loc6659_300_38 : total 38 (slab 28 10000 6659 3 0 0) = 692922789250968 :=
  total_step loc6659_300_37 loc6659_300_s37
private theorem loc6659_300_s38 : slab 28 10000 6659 3 0 0 38 = 17045133072 := by decide +kernel
private theorem loc6659_300_39 : total 39 (slab 28 10000 6659 3 0 0) = 692939834384040 :=
  total_step loc6659_300_38 loc6659_300_s38
private theorem loc6659_300_s39 : slab 28 10000 6659 3 0 0 39 = 11620709919 := by decide +kernel
private theorem loc6659_300_40 : total 40 (slab 28 10000 6659 3 0 0) = 692951455093959 :=
  total_step loc6659_300_39 loc6659_300_s39
private theorem loc6659_300_s40 : slab 28 10000 6659 3 0 0 40 = 8185104403 := by decide +kernel
private theorem loc6659_300_41 : total 41 (slab 28 10000 6659 3 0 0) = 692959640198362 :=
  total_step loc6659_300_40 loc6659_300_s40
private theorem loc6659_300_s41 : slab 28 10000 6659 3 0 0 41 = 5924042325 := by decide +kernel
private theorem loc6659_300_42 : total 42 (slab 28 10000 6659 3 0 0) = 692965564240687 :=
  total_step loc6659_300_41 loc6659_300_s41
private theorem loc6659_300_s42 : slab 28 10000 6659 3 0 0 42 = 4387043222 := by decide +kernel
private theorem loc6659_300_43 : total 43 (slab 28 10000 6659 3 0 0) = 692969951283909 :=
  total_step loc6659_300_42 loc6659_300_s42
private theorem loc6659_300_s43 : slab 28 10000 6659 3 0 0 43 = 3312964735 := by decide +kernel
private theorem loc6659_300_44 : total 44 (slab 28 10000 6659 3 0 0) = 692973264248644 :=
  total_step loc6659_300_43 loc6659_300_s43
private theorem loc6659_300_s44 : slab 28 10000 6659 3 0 0 44 = 2544271361 := by decide +kernel
private theorem loc6659_300_45 : total 45 (slab 28 10000 6659 3 0 0) = 692975808520005 :=
  total_step loc6659_300_44 loc6659_300_s44
private theorem loc6659_300_s45 : slab 28 10000 6659 3 0 0 45 = 1982605117 := by decide +kernel
private theorem loc6659_300_46 : total 46 (slab 28 10000 6659 3 0 0) = 692977791125122 :=
  total_step loc6659_300_45 loc6659_300_s45
private theorem loc6659_300_s46 : slab 28 10000 6659 3 0 0 46 = 1564685489 := by decide +kernel
private theorem loc6659_300_47 : total 47 (slab 28 10000 6659 3 0 0) = 692979355810611 :=
  total_step loc6659_300_46 loc6659_300_s46
private theorem loc6659_300_s47 : slab 28 10000 6659 3 0 0 47 = 1248709190 := by decide +kernel
private theorem loc6659_300_48 : total 48 (slab 28 10000 6659 3 0 0) = 692980604519801 :=
  total_step loc6659_300_47 loc6659_300_s47
private theorem loc6659_300_s48 : slab 28 10000 6659 3 0 0 48 = 1006404808 := by decide +kernel
private theorem loc6659_300_49 : total 49 (slab 28 10000 6659 3 0 0) = 692981610924609 :=
  total_step loc6659_300_48 loc6659_300_s48
private theorem loc6659_300_s49 : slab 28 10000 6659 3 0 0 49 = 818246037 := by decide +kernel
private theorem loc6659_300_50 : total 50 (slab 28 10000 6659 3 0 0) = 692982429170646 :=
  total_step loc6659_300_49 loc6659_300_s49
private theorem loc6659_300_s50 : slab 28 10000 6659 3 0 0 50 = 670488481 := by decide +kernel
private theorem loc6659_300_51 : total 51 (slab 28 10000 6659 3 0 0) = 692983099659127 :=
  total_step loc6659_300_50 loc6659_300_s50
private theorem loc6659_300_s51 : slab 28 10000 6659 3 0 0 51 = 553290192 := by decide +kernel
private theorem loc6659_300_52 : total 52 (slab 28 10000 6659 3 0 0) = 692983652949319 :=
  total_step loc6659_300_51 loc6659_300_s51
private theorem loc6659_300_s52 : slab 28 10000 6659 3 0 0 52 = 459492659 := by decide +kernel
private theorem loc6659_300_53 : total 53 (slab 28 10000 6659 3 0 0) = 692984112441978 :=
  total_step loc6659_300_52 loc6659_300_s52
private theorem loc6659_300_s53 : slab 28 10000 6659 3 0 0 53 = 383814126 := by decide +kernel
private theorem loc6659_300_54 : total 54 (slab 28 10000 6659 3 0 0) = 692984496256104 :=
  total_step loc6659_300_53 loc6659_300_s53
private theorem loc6659_300_s54 : slab 28 10000 6659 3 0 0 54 = 322306988 := by decide +kernel
private theorem loc6659_300_55 : total 55 (slab 28 10000 6659 3 0 0) = 692984818563092 :=
  total_step loc6659_300_54 loc6659_300_s54
private theorem loc6659_300_s55 : slab 28 10000 6659 3 0 0 55 = 271984749 := by decide +kernel
private theorem loc6659_300_56 : total 56 (slab 28 10000 6659 3 0 0) = 692985090547841 :=
  total_step loc6659_300_55 loc6659_300_s55
private theorem loc6659_300_s56 : slab 28 10000 6659 3 0 0 56 = 230563725 := by decide +kernel
private theorem loc6659_300_57 : total 57 (slab 28 10000 6659 3 0 0) = 692985321111566 :=
  total_step loc6659_300_56 loc6659_300_s56
private theorem loc6659_300_part : part 28 10000 6659 3 0 0 = 692985321111566 := loc6659_300_57
private theorem loc6659_301_0 : total 0 (slab 28 10000 6659 3 0 1) = 0 := rfl
private theorem loc6659_301_s0 : slab 28 10000 6659 3 0 1 0 = 244744660 := by decide +kernel
private theorem loc6659_301_1 : total 1 (slab 28 10000 6659 3 0 1) = 244744660 :=
  total_step loc6659_301_0 loc6659_301_s0
private theorem loc6659_301_s1 : slab 28 10000 6659 3 0 1 1 = 289020992 := by decide +kernel
private theorem loc6659_301_2 : total 2 (slab 28 10000 6659 3 0 1) = 533765652 :=
  total_step loc6659_301_1 loc6659_301_s1
private theorem loc6659_301_s2 : slab 28 10000 6659 3 0 1 2 = 342897107 := by decide +kernel
private theorem loc6659_301_3 : total 3 (slab 28 10000 6659 3 0 1) = 876662759 :=
  total_step loc6659_301_2 loc6659_301_s2
private theorem loc6659_301_s3 : slab 28 10000 6659 3 0 1 3 = 408865838 := by decide +kernel
private theorem loc6659_301_4 : total 4 (slab 28 10000 6659 3 0 1) = 1285528597 :=
  total_step loc6659_301_3 loc6659_301_s3
private theorem loc6659_301_s4 : slab 28 10000 6659 3 0 1 4 = 490198486 := by decide +kernel
private theorem loc6659_301_5 : total 5 (slab 28 10000 6659 3 0 1) = 1775727083 :=
  total_step loc6659_301_4 loc6659_301_s4
private theorem loc6659_301_s5 : slab 28 10000 6659 3 0 1 5 = 591237063 := by decide +kernel
private theorem loc6659_301_6 : total 6 (slab 28 10000 6659 3 0 1) = 2366964146 :=
  total_step loc6659_301_5 loc6659_301_s5
private theorem loc6659_301_s6 : slab 28 10000 6659 3 0 1 6 = 717815092 := by decide +kernel
private theorem loc6659_301_7 : total 7 (slab 28 10000 6659 3 0 1) = 3084779238 :=
  total_step loc6659_301_6 loc6659_301_s6
private theorem loc6659_301_s7 : slab 28 10000 6659 3 0 1 7 = 877876673 := by decide +kernel
private theorem loc6659_301_8 : total 8 (slab 28 10000 6659 3 0 1) = 3962655911 :=
  total_step loc6659_301_7 loc6659_301_s7
private theorem loc6659_301_s8 : slab 28 10000 6659 3 0 1 8 = 1082400051 := by decide +kernel
private theorem loc6659_301_9 : total 9 (slab 28 10000 6659 3 0 1) = 5045055962 :=
  total_step loc6659_301_8 loc6659_301_s8
private theorem loc6659_301_s9 : slab 28 10000 6659 3 0 1 9 = 1346802532 := by decide +kernel
private theorem loc6659_301_10 : total 10 (slab 28 10000 6659 3 0 1) = 6391858494 :=
  total_step loc6659_301_9 loc6659_301_s9
private theorem loc6659_301_s10 : slab 28 10000 6659 3 0 1 10 = 1693122810 := by decide +kernel
private theorem loc6659_301_11 : total 11 (slab 28 10000 6659 3 0 1) = 8084981304 :=
  total_step loc6659_301_10 loc6659_301_s10
private theorem loc6659_301_s11 : slab 28 10000 6659 3 0 1 11 = 2153488113 := by decide +kernel
private theorem loc6659_301_12 : total 12 (slab 28 10000 6659 3 0 1) = 10238469417 :=
  total_step loc6659_301_11 loc6659_301_s11
private theorem loc6659_301_s12 : slab 28 10000 6659 3 0 1 12 = 2775763368 := by decide +kernel
private theorem loc6659_301_13 : total 13 (slab 28 10000 6659 3 0 1) = 13014232785 :=
  total_step loc6659_301_12 loc6659_301_s12
private theorem loc6659_301_s13 : slab 28 10000 6659 3 0 1 13 = 3633022597 := by decide +kernel
private theorem loc6659_301_14 : total 14 (slab 28 10000 6659 3 0 1) = 16647255382 :=
  total_step loc6659_301_13 loc6659_301_s13
private theorem loc6659_301_s14 : slab 28 10000 6659 3 0 1 14 = 4839939201 := by decide +kernel
private theorem loc6659_301_15 : total 15 (slab 28 10000 6659 3 0 1) = 21487194583 :=
  total_step loc6659_301_14 loc6659_301_s14
private theorem loc6659_301_s15 : slab 28 10000 6659 3 0 1 15 = 6582199038 := by decide +kernel
private theorem loc6659_301_16 : total 16 (slab 28 10000 6659 3 0 1) = 28069393621 :=
  total_step loc6659_301_15 loc6659_301_s15
private theorem loc6659_301_s16 : slab 28 10000 6659 3 0 1 16 = 9171515621 := by decide +kernel
private theorem loc6659_301_17 : total 17 (slab 28 10000 6659 3 0 1) = 37240909242 :=
  total_step loc6659_301_16 loc6659_301_s16
private theorem loc6659_301_s17 : slab 28 10000 6659 3 0 1 17 = 13153583416 := by decide +kernel
private theorem loc6659_301_18 : total 18 (slab 28 10000 6659 3 0 1) = 50394492658 :=
  total_step loc6659_301_17 loc6659_301_s17
private theorem loc6659_301_s18 : slab 28 10000 6659 3 0 1 18 = 19532134013 := by decide +kernel
private theorem loc6659_301_19 : total 19 (slab 28 10000 6659 3 0 1) = 69926626671 :=
  total_step loc6659_301_18 loc6659_301_s18
private theorem loc6659_301_s19 : slab 28 10000 6659 3 0 1 19 = 30265994161 := by decide +kernel
private theorem loc6659_301_20 : total 20 (slab 28 10000 6659 3 0 1) = 100192620832 :=
  total_step loc6659_301_19 loc6659_301_s19
private theorem loc6659_301_s20 : slab 28 10000 6659 3 0 1 20 = 49464235638 := by decide +kernel
private theorem loc6659_301_21 : total 21 (slab 28 10000 6659 3 0 1) = 149656856470 :=
  total_step loc6659_301_20 loc6659_301_s20
private theorem loc6659_301_s21 : slab 28 10000 6659 3 0 1 21 = 86560401101 := by decide +kernel
private theorem loc6659_301_22 : total 22 (slab 28 10000 6659 3 0 1) = 236217257571 :=
  total_step loc6659_301_21 loc6659_301_s21
private theorem loc6659_301_s22 : slab 28 10000 6659 3 0 1 22 = 165879330382 := by decide +kernel
private theorem loc6659_301_23 : total 23 (slab 28 10000 6659 3 0 1) = 402096587953 :=
  total_step loc6659_301_22 loc6659_301_s22
private theorem loc6659_301_s23 : slab 28 10000 6659 3 0 1 23 = 360708469402 := by decide +kernel
private theorem loc6659_301_24 : total 24 (slab 28 10000 6659 3 0 1) = 762805057355 :=
  total_step loc6659_301_23 loc6659_301_s23
private theorem loc6659_301_s24 : slab 28 10000 6659 3 0 1 24 = 946274527213 := by decide +kernel
private theorem loc6659_301_25 : total 25 (slab 28 10000 6659 3 0 1) = 1709079584568 :=
  total_step loc6659_301_24 loc6659_301_s24
private theorem loc6659_301_s25 : slab 28 10000 6659 3 0 1 25 = 3364830002180 := by decide +kernel
private theorem loc6659_301_26 : total 26 (slab 28 10000 6659 3 0 1) = 5073909586748 :=
  total_step loc6659_301_25 loc6659_301_s25
private theorem loc6659_301_s26 : slab 28 10000 6659 3 0 1 26 = 20224439872514 := by decide +kernel
private theorem loc6659_301_27 : total 27 (slab 28 10000 6659 3 0 1) = 25298349459262 :=
  total_step loc6659_301_26 loc6659_301_s26
private theorem loc6659_301_s27 : slab 28 10000 6659 3 0 1 27 = 256833554453448 := by decide +kernel
private theorem loc6659_301_28 : total 28 (slab 28 10000 6659 3 0 1) = 282131903912710 :=
  total_step loc6659_301_27 loc6659_301_s27
private theorem loc6659_301_s28 : slab 28 10000 6659 3 0 1 28 = 420014131366632 := by decide +kernel
private theorem loc6659_301_29 : total 29 (slab 28 10000 6659 3 0 1) = 702146035279342 :=
  total_step loc6659_301_28 loc6659_301_s28
private theorem loc6659_301_s29 : slab 28 10000 6659 3 0 1 29 = 43957004210115 := by decide +kernel
private theorem loc6659_301_30 : total 30 (slab 28 10000 6659 3 0 1) = 746103039489457 :=
  total_step loc6659_301_29 loc6659_301_s29
private theorem loc6659_301_s30 : slab 28 10000 6659 3 0 1 30 = 5689253850036 := by decide +kernel
private theorem loc6659_301_31 : total 31 (slab 28 10000 6659 3 0 1) = 751792293339493 :=
  total_step loc6659_301_30 loc6659_301_s30
private theorem loc6659_301_s31 : slab 28 10000 6659 3 0 1 31 = 1384763816894 := by decide +kernel
private theorem loc6659_301_32 : total 32 (slab 28 10000 6659 3 0 1) = 753177057156387 :=
  total_step loc6659_301_31 loc6659_301_s31
private theorem loc6659_301_s32 : slab 28 10000 6659 3 0 1 32 = 485177593117 := by decide +kernel
private theorem loc6659_301_33 : total 33 (slab 28 10000 6659 3 0 1) = 753662234749504 :=
  total_step loc6659_301_32 loc6659_301_s32
private theorem loc6659_301_s33 : slab 28 10000 6659 3 0 1 33 = 211415813088 := by decide +kernel
private theorem loc6659_301_34 : total 34 (slab 28 10000 6659 3 0 1) = 753873650562592 :=
  total_step loc6659_301_33 loc6659_301_s33
private theorem loc6659_301_s34 : slab 28 10000 6659 3 0 1 34 = 106284968341 := by decide +kernel
private theorem loc6659_301_35 : total 35 (slab 28 10000 6659 3 0 1) = 753979935530933 :=
  total_step loc6659_301_34 loc6659_301_s34
private theorem loc6659_301_s35 : slab 28 10000 6659 3 0 1 35 = 59098950351 := by decide +kernel
private theorem loc6659_301_36 : total 36 (slab 28 10000 6659 3 0 1) = 754039034481284 :=
  total_step loc6659_301_35 loc6659_301_s35
private theorem loc6659_301_s36 : slab 28 10000 6659 3 0 1 36 = 35414391523 := by decide +kernel
private theorem loc6659_301_37 : total 37 (slab 28 10000 6659 3 0 1) = 754074448872807 :=
  total_step loc6659_301_36 loc6659_301_s36
private theorem loc6659_301_s37 : slab 28 10000 6659 3 0 1 37 = 22481536944 := by decide +kernel
private theorem loc6659_301_38 : total 38 (slab 28 10000 6659 3 0 1) = 754096930409751 :=
  total_step loc6659_301_37 loc6659_301_s37
private theorem loc6659_301_s38 : slab 28 10000 6659 3 0 1 38 = 14939561818 := by decide +kernel
private theorem loc6659_301_39 : total 39 (slab 28 10000 6659 3 0 1) = 754111869971569 :=
  total_step loc6659_301_38 loc6659_301_s38
private theorem loc6659_301_s39 : slab 28 10000 6659 3 0 1 39 = 10302891956 := by decide +kernel
private theorem loc6659_301_40 : total 40 (slab 28 10000 6659 3 0 1) = 754122172863525 :=
  total_step loc6659_301_39 loc6659_301_s39
private theorem loc6659_301_s40 : slab 28 10000 6659 3 0 1 40 = 7326130712 := by decide +kernel
private theorem loc6659_301_41 : total 41 (slab 28 10000 6659 3 0 1) = 754129498994237 :=
  total_step loc6659_301_40 loc6659_301_s40
private theorem loc6659_301_s41 : slab 28 10000 6659 3 0 1 41 = 5344618882 := by decide +kernel
private theorem loc6659_301_42 : total 42 (slab 28 10000 6659 3 0 1) = 754134843613119 :=
  total_step loc6659_301_41 loc6659_301_s41
private theorem loc6659_301_s42 : slab 28 10000 6659 3 0 1 42 = 3984547251 := by decide +kernel
private theorem loc6659_301_43 : total 43 (slab 28 10000 6659 3 0 1) = 754138828160370 :=
  total_step loc6659_301_42 loc6659_301_s42
private theorem loc6659_301_s43 : slab 28 10000 6659 3 0 1 43 = 3026171525 := by decide +kernel
private theorem loc6659_301_44 : total 44 (slab 28 10000 6659 3 0 1) = 754141854331895 :=
  total_step loc6659_301_43 loc6659_301_s43
private theorem loc6659_301_s44 : slab 28 10000 6659 3 0 1 44 = 2335328273 := by decide +kernel
private theorem loc6659_301_45 : total 45 (slab 28 10000 6659 3 0 1) = 754144189660168 :=
  total_step loc6659_301_44 loc6659_301_s44
private theorem loc6659_301_s45 : slab 28 10000 6659 3 0 1 45 = 1827371522 := by decide +kernel
private theorem loc6659_301_46 : total 46 (slab 28 10000 6659 3 0 1) = 754146017031690 :=
  total_step loc6659_301_45 loc6659_301_s45
private theorem loc6659_301_s46 : slab 28 10000 6659 3 0 1 46 = 1447339470 := by decide +kernel
private theorem loc6659_301_47 : total 47 (slab 28 10000 6659 3 0 1) = 754147464371160 :=
  total_step loc6659_301_46 loc6659_301_s46
private theorem loc6659_301_s47 : slab 28 10000 6659 3 0 1 47 = 1158627072 := by decide +kernel
private theorem loc6659_301_48 : total 48 (slab 28 10000 6659 3 0 1) = 754148622998232 :=
  total_step loc6659_301_47 loc6659_301_s47
private theorem loc6659_301_s48 : slab 28 10000 6659 3 0 1 48 = 936296419 := by decide +kernel
private theorem loc6659_301_49 : total 49 (slab 28 10000 6659 3 0 1) = 754149559294651 :=
  total_step loc6659_301_48 loc6659_301_s48
private theorem loc6659_301_s49 : slab 28 10000 6659 3 0 1 49 = 763009736 := by decide +kernel
private theorem loc6659_301_50 : total 50 (slab 28 10000 6659 3 0 1) = 754150322304387 :=
  total_step loc6659_301_49 loc6659_301_s49
private theorem loc6659_301_s50 : slab 28 10000 6659 3 0 1 50 = 626490117 := by decide +kernel
private theorem loc6659_301_51 : total 51 (slab 28 10000 6659 3 0 1) = 754150948794504 :=
  total_step loc6659_301_50 loc6659_301_s50
private theorem loc6659_301_s51 : slab 28 10000 6659 3 0 1 51 = 517897967 := by decide +kernel
private theorem loc6659_301_52 : total 52 (slab 28 10000 6659 3 0 1) = 754151466692471 :=
  total_step loc6659_301_51 loc6659_301_s51
private theorem loc6659_301_s52 : slab 28 10000 6659 3 0 1 52 = 430771830 := by decide +kernel
private theorem loc6659_301_53 : total 53 (slab 28 10000 6659 3 0 1) = 754151897464301 :=
  total_step loc6659_301_52 loc6659_301_s52
private theorem loc6659_301_s53 : slab 28 10000 6659 3 0 1 53 = 360322763 := by decide +kernel
private theorem loc6659_301_54 : total 54 (slab 28 10000 6659 3 0 1) = 754152257787064 :=
  total_step loc6659_301_53 loc6659_301_s53
private theorem loc6659_301_s54 : slab 28 10000 6659 3 0 1 54 = 302956004 := by decide +kernel
private theorem loc6659_301_55 : total 55 (slab 28 10000 6659 3 0 1) = 754152560743068 :=
  total_step loc6659_301_54 loc6659_301_s54
private theorem loc6659_301_s55 : slab 28 10000 6659 3 0 1 55 = 255942135 := by decide +kernel
private theorem loc6659_301_56 : total 56 (slab 28 10000 6659 3 0 1) = 754152816685203 :=
  total_step loc6659_301_55 loc6659_301_s55
private theorem loc6659_301_s56 : slab 28 10000 6659 3 0 1 56 = 217186635 := by decide +kernel
private theorem loc6659_301_57 : total 57 (slab 28 10000 6659 3 0 1) = 754153033871838 :=
  total_step loc6659_301_56 loc6659_301_s56
private theorem loc6659_301_part : part 28 10000 6659 3 0 1 = 754153033871838 := loc6659_301_57
theorem loc6659_30 : units 28 10000 6659 3 0 = 1447138354983404 := by
  rw [units,loc6659_300_part,loc6659_301_part]

private theorem loc6659_310_0 : total 0 (slab 28 10000 6659 3 1 0) = 0 := rfl
private theorem loc6659_310_s0 : slab 28 10000 6659 3 1 0 0 = 54942772 := by decide +kernel
private theorem loc6659_310_1 : total 1 (slab 28 10000 6659 3 1 0) = 54942772 :=
  total_step loc6659_310_0 loc6659_310_s0
private theorem loc6659_310_s1 : slab 28 10000 6659 3 1 0 1 = 65171872 := by decide +kernel
private theorem loc6659_310_2 : total 2 (slab 28 10000 6659 3 1 0) = 120114644 :=
  total_step loc6659_310_1 loc6659_310_s1
private theorem loc6659_310_s2 : slab 28 10000 6659 3 1 0 2 = 77625412 := by decide +kernel
private theorem loc6659_310_3 : total 3 (slab 28 10000 6659 3 1 0) = 197740056 :=
  total_step loc6659_310_2 loc6659_310_s2
private theorem loc6659_310_s3 : slab 28 10000 6659 3 1 0 3 = 92875224 := by decide +kernel
private theorem loc6659_310_4 : total 4 (slab 28 10000 6659 3 1 0) = 290615280 :=
  total_step loc6659_310_3 loc6659_310_s3
private theorem loc6659_310_s4 : slab 28 10000 6659 3 1 0 4 = 111669276 := by decide +kernel
private theorem loc6659_310_5 : total 5 (slab 28 10000 6659 3 1 0) = 402284556 :=
  total_step loc6659_310_4 loc6659_310_s4
private theorem loc6659_310_s5 : slab 28 10000 6659 3 1 0 5 = 134996072 := by decide +kernel
private theorem loc6659_310_6 : total 6 (slab 28 10000 6659 3 1 0) = 537280628 :=
  total_step loc6659_310_5 loc6659_310_s5
private theorem loc6659_310_s6 : slab 28 10000 6659 3 1 0 6 = 164177980 := by decide +kernel
private theorem loc6659_310_7 : total 7 (slab 28 10000 6659 3 1 0) = 701458608 :=
  total_step loc6659_310_6 loc6659_310_s6
private theorem loc6659_310_s7 : slab 28 10000 6659 3 1 0 7 = 201007342 := by decide +kernel
private theorem loc6659_310_8 : total 8 (slab 28 10000 6659 3 1 0) = 902465950 :=
  total_step loc6659_310_7 loc6659_310_s7
private theorem loc6659_310_s8 : slab 28 10000 6659 3 1 0 8 = 247948002 := by decide +kernel
private theorem loc6659_310_9 : total 9 (slab 28 10000 6659 3 1 0) = 1150413952 :=
  total_step loc6659_310_8 loc6659_310_s8
private theorem loc6659_310_s9 : slab 28 10000 6659 3 1 0 9 = 308440698 := by decide +kernel
private theorem loc6659_310_10 : total 10 (slab 28 10000 6659 3 1 0) = 1458854650 :=
  total_step loc6659_310_9 loc6659_310_s9
private theorem loc6659_310_s10 : slab 28 10000 6659 3 1 0 10 = 387373364 := by decide +kernel
private theorem loc6659_310_11 : total 11 (slab 28 10000 6659 3 1 0) = 1846228014 :=
  total_step loc6659_310_10 loc6659_310_s10
private theorem loc6659_310_s11 : slab 28 10000 6659 3 1 0 11 = 491822780 := by decide +kernel
private theorem loc6659_310_12 : total 12 (slab 28 10000 6659 3 1 0) = 2338050794 :=
  total_step loc6659_310_11 loc6659_310_s11
private theorem loc6659_310_s12 : slab 28 10000 6659 3 1 0 12 = 632252506 := by decide +kernel
private theorem loc6659_310_13 : total 13 (slab 28 10000 6659 3 1 0) = 2970303300 :=
  total_step loc6659_310_12 loc6659_310_s12
private theorem loc6659_310_s13 : slab 28 10000 6659 3 1 0 13 = 824501794 := by decide +kernel
private theorem loc6659_310_14 : total 14 (slab 28 10000 6659 3 1 0) = 3794805094 :=
  total_step loc6659_310_13 loc6659_310_s13
private theorem loc6659_310_s14 : slab 28 10000 6659 3 1 0 14 = 1093189312 := by decide +kernel
private theorem loc6659_310_15 : total 15 (slab 28 10000 6659 3 1 0) = 4887994406 :=
  total_step loc6659_310_14 loc6659_310_s14
private theorem loc6659_310_s15 : slab 28 10000 6659 3 1 0 15 = 1477744962 := by decide +kernel
private theorem loc6659_310_16 : total 16 (slab 28 10000 6659 3 1 0) = 6365739368 :=
  total_step loc6659_310_15 loc6659_310_s15
private theorem loc6659_310_s16 : slab 28 10000 6659 3 1 0 16 = 2043530514 := by decide +kernel
private theorem loc6659_310_17 : total 17 (slab 28 10000 6659 3 1 0) = 8409269882 :=
  total_step loc6659_310_16 loc6659_310_s16
private theorem loc6659_310_s17 : slab 28 10000 6659 3 1 0 17 = 2903296596 := by decide +kernel
private theorem loc6659_310_18 : total 18 (slab 28 10000 6659 3 1 0) = 11312566478 :=
  total_step loc6659_310_17 loc6659_310_s17
private theorem loc6659_310_s18 : slab 28 10000 6659 3 1 0 18 = 4260846902 := by decide +kernel
private theorem loc6659_310_19 : total 19 (slab 28 10000 6659 3 1 0) = 15573413380 :=
  total_step loc6659_310_18 loc6659_310_s18
private theorem loc6659_310_s19 : slab 28 10000 6659 3 1 0 19 = 6505650724 := by decide +kernel
private theorem loc6659_310_20 : total 20 (slab 28 10000 6659 3 1 0) = 22079064104 :=
  total_step loc6659_310_19 loc6659_310_s19
private theorem loc6659_310_s20 : slab 28 10000 6659 3 1 0 20 = 10433907032 := by decide +kernel
private theorem loc6659_310_21 : total 21 (slab 28 10000 6659 3 1 0) = 32512971136 :=
  total_step loc6659_310_20 loc6659_310_s20
private theorem loc6659_310_s21 : slab 28 10000 6659 3 1 0 21 = 17815094706 := by decide +kernel
private theorem loc6659_310_22 : total 22 (slab 28 10000 6659 3 1 0) = 50328065842 :=
  total_step loc6659_310_21 loc6659_310_s21
private theorem loc6659_310_s22 : slab 28 10000 6659 3 1 0 22 = 33022910508 := by decide +kernel
private theorem loc6659_310_23 : total 23 (slab 28 10000 6659 3 1 0) = 83350976350 :=
  total_step loc6659_310_22 loc6659_310_s22
private theorem loc6659_310_s23 : slab 28 10000 6659 3 1 0 23 = 68494253504 := by decide +kernel
private theorem loc6659_310_24 : total 24 (slab 28 10000 6659 3 1 0) = 151845229854 :=
  total_step loc6659_310_23 loc6659_310_s23
private theorem loc6659_310_s24 : slab 28 10000 6659 3 1 0 24 = 167058991358 := by decide +kernel
private theorem loc6659_310_25 : total 25 (slab 28 10000 6659 3 1 0) = 318904221212 :=
  total_step loc6659_310_24 loc6659_310_s24
private theorem loc6659_310_s25 : slab 28 10000 6659 3 1 0 25 = 519976857944 := by decide +kernel
private theorem loc6659_310_26 : total 26 (slab 28 10000 6659 3 1 0) = 838881079156 :=
  total_step loc6659_310_25 loc6659_310_s25
private theorem loc6659_310_s26 : slab 28 10000 6659 3 1 0 26 = 2253128539016 := by decide +kernel
private theorem loc6659_310_27 : total 27 (slab 28 10000 6659 3 1 0) = 3092009618172 :=
  total_step loc6659_310_26 loc6659_310_s26
private theorem loc6659_310_s27 : slab 28 10000 6659 3 1 0 27 = 11412692537354 := by decide +kernel
private theorem loc6659_310_28 : total 28 (slab 28 10000 6659 3 1 0) = 14504702155526 :=
  total_step loc6659_310_27 loc6659_310_s27
private theorem loc6659_310_s28 : slab 28 10000 6659 3 1 0 28 = 26630130769158 := by decide +kernel
private theorem loc6659_310_29 : total 29 (slab 28 10000 6659 3 1 0) = 41134832924684 :=
  total_step loc6659_310_28 loc6659_310_s28
private theorem loc6659_310_s29 : slab 28 10000 6659 3 1 0 29 = 11412692537354 := by decide +kernel
private theorem loc6659_310_30 : total 30 (slab 28 10000 6659 3 1 0) = 52547525462038 :=
  total_step loc6659_310_29 loc6659_310_s29
private theorem loc6659_310_s30 : slab 28 10000 6659 3 1 0 30 = 2253128539016 := by decide +kernel
private theorem loc6659_310_31 : total 31 (slab 28 10000 6659 3 1 0) = 54800654001054 :=
  total_step loc6659_310_30 loc6659_310_s30
private theorem loc6659_310_s31 : slab 28 10000 6659 3 1 0 31 = 519976857944 := by decide +kernel
private theorem loc6659_310_32 : total 32 (slab 28 10000 6659 3 1 0) = 55320630858998 :=
  total_step loc6659_310_31 loc6659_310_s31
private theorem loc6659_310_s32 : slab 28 10000 6659 3 1 0 32 = 167058991358 := by decide +kernel
private theorem loc6659_310_33 : total 33 (slab 28 10000 6659 3 1 0) = 55487689850356 :=
  total_step loc6659_310_32 loc6659_310_s32
private theorem loc6659_310_s33 : slab 28 10000 6659 3 1 0 33 = 68494253504 := by decide +kernel
private theorem loc6659_310_34 : total 34 (slab 28 10000 6659 3 1 0) = 55556184103860 :=
  total_step loc6659_310_33 loc6659_310_s33
private theorem loc6659_310_s34 : slab 28 10000 6659 3 1 0 34 = 33022910508 := by decide +kernel
private theorem loc6659_310_35 : total 35 (slab 28 10000 6659 3 1 0) = 55589207014368 :=
  total_step loc6659_310_34 loc6659_310_s34
private theorem loc6659_310_s35 : slab 28 10000 6659 3 1 0 35 = 17815094706 := by decide +kernel
private theorem loc6659_310_36 : total 36 (slab 28 10000 6659 3 1 0) = 55607022109074 :=
  total_step loc6659_310_35 loc6659_310_s35
private theorem loc6659_310_s36 : slab 28 10000 6659 3 1 0 36 = 10433907032 := by decide +kernel
private theorem loc6659_310_37 : total 37 (slab 28 10000 6659 3 1 0) = 55617456016106 :=
  total_step loc6659_310_36 loc6659_310_s36
private theorem loc6659_310_s37 : slab 28 10000 6659 3 1 0 37 = 6505650724 := by decide +kernel
private theorem loc6659_310_38 : total 38 (slab 28 10000 6659 3 1 0) = 55623961666830 :=
  total_step loc6659_310_37 loc6659_310_s37
private theorem loc6659_310_s38 : slab 28 10000 6659 3 1 0 38 = 4260846902 := by decide +kernel
private theorem loc6659_310_39 : total 39 (slab 28 10000 6659 3 1 0) = 55628222513732 :=
  total_step loc6659_310_38 loc6659_310_s38
private theorem loc6659_310_s39 : slab 28 10000 6659 3 1 0 39 = 2903296596 := by decide +kernel
private theorem loc6659_310_40 : total 40 (slab 28 10000 6659 3 1 0) = 55631125810328 :=
  total_step loc6659_310_39 loc6659_310_s39
private theorem loc6659_310_s40 : slab 28 10000 6659 3 1 0 40 = 2043530514 := by decide +kernel
private theorem loc6659_310_41 : total 41 (slab 28 10000 6659 3 1 0) = 55633169340842 :=
  total_step loc6659_310_40 loc6659_310_s40
private theorem loc6659_310_s41 : slab 28 10000 6659 3 1 0 41 = 1477744962 := by decide +kernel
private theorem loc6659_310_42 : total 42 (slab 28 10000 6659 3 1 0) = 55634647085804 :=
  total_step loc6659_310_41 loc6659_310_s41
private theorem loc6659_310_s42 : slab 28 10000 6659 3 1 0 42 = 1093189312 := by decide +kernel
private theorem loc6659_310_43 : total 43 (slab 28 10000 6659 3 1 0) = 55635740275116 :=
  total_step loc6659_310_42 loc6659_310_s42
private theorem loc6659_310_s43 : slab 28 10000 6659 3 1 0 43 = 824501794 := by decide +kernel
private theorem loc6659_310_44 : total 44 (slab 28 10000 6659 3 1 0) = 55636564776910 :=
  total_step loc6659_310_43 loc6659_310_s43
private theorem loc6659_310_s44 : slab 28 10000 6659 3 1 0 44 = 632252506 := by decide +kernel
private theorem loc6659_310_45 : total 45 (slab 28 10000 6659 3 1 0) = 55637197029416 :=
  total_step loc6659_310_44 loc6659_310_s44
private theorem loc6659_310_s45 : slab 28 10000 6659 3 1 0 45 = 491822780 := by decide +kernel
private theorem loc6659_310_46 : total 46 (slab 28 10000 6659 3 1 0) = 55637688852196 :=
  total_step loc6659_310_45 loc6659_310_s45
private theorem loc6659_310_s46 : slab 28 10000 6659 3 1 0 46 = 387373364 := by decide +kernel
private theorem loc6659_310_47 : total 47 (slab 28 10000 6659 3 1 0) = 55638076225560 :=
  total_step loc6659_310_46 loc6659_310_s46
private theorem loc6659_310_s47 : slab 28 10000 6659 3 1 0 47 = 308440698 := by decide +kernel
private theorem loc6659_310_48 : total 48 (slab 28 10000 6659 3 1 0) = 55638384666258 :=
  total_step loc6659_310_47 loc6659_310_s47
private theorem loc6659_310_s48 : slab 28 10000 6659 3 1 0 48 = 247948002 := by decide +kernel
private theorem loc6659_310_49 : total 49 (slab 28 10000 6659 3 1 0) = 55638632614260 :=
  total_step loc6659_310_48 loc6659_310_s48
private theorem loc6659_310_s49 : slab 28 10000 6659 3 1 0 49 = 201007342 := by decide +kernel
private theorem loc6659_310_50 : total 50 (slab 28 10000 6659 3 1 0) = 55638833621602 :=
  total_step loc6659_310_49 loc6659_310_s49
private theorem loc6659_310_s50 : slab 28 10000 6659 3 1 0 50 = 164177980 := by decide +kernel
private theorem loc6659_310_51 : total 51 (slab 28 10000 6659 3 1 0) = 55638997799582 :=
  total_step loc6659_310_50 loc6659_310_s50
private theorem loc6659_310_s51 : slab 28 10000 6659 3 1 0 51 = 134996072 := by decide +kernel
private theorem loc6659_310_52 : total 52 (slab 28 10000 6659 3 1 0) = 55639132795654 :=
  total_step loc6659_310_51 loc6659_310_s51
private theorem loc6659_310_s52 : slab 28 10000 6659 3 1 0 52 = 111669276 := by decide +kernel
private theorem loc6659_310_53 : total 53 (slab 28 10000 6659 3 1 0) = 55639244464930 :=
  total_step loc6659_310_52 loc6659_310_s52
private theorem loc6659_310_s53 : slab 28 10000 6659 3 1 0 53 = 92875224 := by decide +kernel
private theorem loc6659_310_54 : total 54 (slab 28 10000 6659 3 1 0) = 55639337340154 :=
  total_step loc6659_310_53 loc6659_310_s53
private theorem loc6659_310_s54 : slab 28 10000 6659 3 1 0 54 = 77625412 := by decide +kernel
private theorem loc6659_310_55 : total 55 (slab 28 10000 6659 3 1 0) = 55639414965566 :=
  total_step loc6659_310_54 loc6659_310_s54
private theorem loc6659_310_s55 : slab 28 10000 6659 3 1 0 55 = 65171872 := by decide +kernel
private theorem loc6659_310_56 : total 56 (slab 28 10000 6659 3 1 0) = 55639480137438 :=
  total_step loc6659_310_55 loc6659_310_s55
private theorem loc6659_310_s56 : slab 28 10000 6659 3 1 0 56 = 54942772 := by decide +kernel
private theorem loc6659_310_57 : total 57 (slab 28 10000 6659 3 1 0) = 55639535080210 :=
  total_step loc6659_310_56 loc6659_310_s56
private theorem loc6659_310_part : part 28 10000 6659 3 1 0 = 55639535080210 := loc6659_310_57
private theorem loc6659_311_0 : total 0 (slab 28 10000 6659 3 1 1) = 0 := rfl
private theorem loc6659_311_s0 : slab 28 10000 6659 3 1 1 0 = 58427701 := by decide +kernel
private theorem loc6659_311_1 : total 1 (slab 28 10000 6659 3 1 1) = 58427701 :=
  total_step loc6659_311_0 loc6659_311_s0
private theorem loc6659_311_s1 : slab 28 10000 6659 3 1 1 1 = 69369582 := by decide +kernel
private theorem loc6659_311_2 : total 2 (slab 28 10000 6659 3 1 1) = 127797283 :=
  total_step loc6659_311_1 loc6659_311_s1
private theorem loc6659_311_s2 : slab 28 10000 6659 3 1 1 2 = 82710798 := by decide +kernel
private theorem loc6659_311_3 : total 3 (slab 28 10000 6659 3 1 1) = 210508081 :=
  total_step loc6659_311_2 loc6659_311_s2
private theorem loc6659_311_s3 : slab 28 10000 6659 3 1 1 3 = 99075677 := by decide +kernel
private theorem loc6659_311_4 : total 4 (slab 28 10000 6659 3 1 1) = 309583758 :=
  total_step loc6659_311_3 loc6659_311_s3
private theorem loc6659_311_s4 : slab 28 10000 6659 3 1 1 4 = 119283380 := by decide +kernel
private theorem loc6659_311_5 : total 5 (slab 28 10000 6659 3 1 1) = 428867138 :=
  total_step loc6659_311_4 loc6659_311_s4
private theorem loc6659_311_s5 : slab 28 10000 6659 3 1 1 5 = 144421070 := by decide +kernel
private theorem loc6659_311_6 : total 6 (slab 28 10000 6659 3 1 1) = 573288208 :=
  total_step loc6659_311_5 loc6659_311_s5
private theorem loc6659_311_s6 : slab 28 10000 6659 3 1 1 6 = 175949512 := by decide +kernel
private theorem loc6659_311_7 : total 7 (slab 28 10000 6659 3 1 1) = 749237720 :=
  total_step loc6659_311_6 loc6659_311_s6
private theorem loc6659_311_s7 : slab 28 10000 6659 3 1 1 7 = 215857493 := by decide +kernel
private theorem loc6659_311_8 : total 8 (slab 28 10000 6659 3 1 1) = 965095213 :=
  total_step loc6659_311_7 loc6659_311_s7
private theorem loc6659_311_s8 : slab 28 10000 6659 3 1 1 8 = 266893368 := by decide +kernel
private theorem loc6659_311_9 : total 9 (slab 28 10000 6659 3 1 1) = 1231988581 :=
  total_step loc6659_311_8 loc6659_311_s8
private theorem loc6659_311_s9 : slab 28 10000 6659 3 1 1 9 = 332916562 := by decide +kernel
private theorem loc6659_311_10 : total 10 (slab 28 10000 6659 3 1 1) = 1564905143 :=
  total_step loc6659_311_9 loc6659_311_s9
private theorem loc6659_311_s10 : slab 28 10000 6659 3 1 1 10 = 419443830 := by decide +kernel
private theorem loc6659_311_11 : total 11 (slab 28 10000 6659 3 1 1) = 1984348973 :=
  total_step loc6659_311_10 loc6659_311_s10
private theorem loc6659_311_s11 : slab 28 10000 6659 3 1 1 11 = 534517045 := by decide +kernel
private theorem loc6659_311_12 : total 12 (slab 28 10000 6659 3 1 1) = 2518866018 :=
  total_step loc6659_311_11 loc6659_311_s11
private theorem loc6659_311_s12 : slab 28 10000 6659 3 1 1 12 = 690117044 := by decide +kernel
private theorem loc6659_311_13 : total 13 (slab 28 10000 6659 3 1 1) = 3208983062 :=
  total_step loc6659_311_12 loc6659_311_s12
private theorem loc6659_311_s13 : slab 28 10000 6659 3 1 1 13 = 904534100 := by decide +kernel
private theorem loc6659_311_14 : total 14 (slab 28 10000 6659 3 1 1) = 4113517162 :=
  total_step loc6659_311_13 loc6659_311_s13
private theorem loc6659_311_s14 : slab 28 10000 6659 3 1 1 14 = 1206470594 := by decide +kernel
private theorem loc6659_311_15 : total 15 (slab 28 10000 6659 3 1 1) = 5319987756 :=
  total_step loc6659_311_14 loc6659_311_s14
private theorem loc6659_311_s15 : slab 28 10000 6659 3 1 1 15 = 1642402091 := by decide +kernel
private theorem loc6659_311_16 : total 16 (slab 28 10000 6659 3 1 1) = 6962389847 :=
  total_step loc6659_311_15 loc6659_311_s15
private theorem loc6659_311_s16 : slab 28 10000 6659 3 1 1 16 = 2290347717 := by decide +kernel
private theorem loc6659_311_17 : total 17 (slab 28 10000 6659 3 1 1) = 9252737564 :=
  total_step loc6659_311_16 loc6659_311_s16
private theorem loc6659_311_s17 : slab 28 10000 6659 3 1 1 17 = 3286888986 := by decide +kernel
private theorem loc6659_311_18 : total 18 (slab 28 10000 6659 3 1 1) = 12539626550 :=
  total_step loc6659_311_17 loc6659_311_s17
private theorem loc6659_311_s18 : slab 28 10000 6659 3 1 1 18 = 4883248464 := by decide +kernel
private theorem loc6659_311_19 : total 19 (slab 28 10000 6659 3 1 1) = 17422875014 :=
  total_step loc6659_311_18 loc6659_311_s18
private theorem loc6659_311_s19 : slab 28 10000 6659 3 1 1 19 = 7569697679 := by decide +kernel
private theorem loc6659_311_20 : total 20 (slab 28 10000 6659 3 1 1) = 24992572693 :=
  total_step loc6659_311_19 loc6659_311_s19
private theorem loc6659_311_s20 : slab 28 10000 6659 3 1 1 20 = 12374688237 := by decide +kernel
private theorem loc6659_311_21 : total 21 (slab 28 10000 6659 3 1 1) = 37367260930 :=
  total_step loc6659_311_20 loc6659_311_s20
private theorem loc6659_311_s21 : slab 28 10000 6659 3 1 1 21 = 21659334907 := by decide +kernel
private theorem loc6659_311_22 : total 22 (slab 28 10000 6659 3 1 1) = 59026595837 :=
  total_step loc6659_311_21 loc6659_311_s21
private theorem loc6659_311_s22 : slab 28 10000 6659 3 1 1 22 = 41512321597 := by decide +kernel
private theorem loc6659_311_23 : total 23 (slab 28 10000 6659 3 1 1) = 100538917434 :=
  total_step loc6659_311_22 loc6659_311_s22
private theorem loc6659_311_s23 : slab 28 10000 6659 3 1 1 23 = 90294455161 := by decide +kernel
private theorem loc6659_311_24 : total 24 (slab 28 10000 6659 3 1 1) = 190833372595 :=
  total_step loc6659_311_23 loc6659_311_s23
private theorem loc6659_311_s24 : slab 28 10000 6659 3 1 1 24 = 237619169470 := by decide +kernel
private theorem loc6659_311_25 : total 25 (slab 28 10000 6659 3 1 1) = 428452542065 :=
  total_step loc6659_311_24 loc6659_311_s24
private theorem loc6659_311_s25 : slab 28 10000 6659 3 1 1 25 = 878010978632 := by decide +kernel
private theorem loc6659_311_26 : total 26 (slab 28 10000 6659 3 1 1) = 1306463520697 :=
  total_step loc6659_311_25 loc6659_311_s25
private theorem loc6659_311_s26 : slab 28 10000 6659 3 1 1 26 = 7067733731053 := by decide +kernel
private theorem loc6659_311_27 : total 27 (slab 28 10000 6659 3 1 1) = 8374197251750 :=
  total_step loc6659_311_26 loc6659_311_s26
private theorem loc6659_311_s27 : slab 28 10000 6659 3 1 1 27 = 229427567995489 := by decide +kernel
private theorem loc6659_311_28 : total 28 (slab 28 10000 6659 3 1 1) = 237801765247239 :=
  total_step loc6659_311_27 loc6659_311_s27
private theorem loc6659_311_s28 : slab 28 10000 6659 3 1 1 28 = 409878329224156 := by decide +kernel
private theorem loc6659_311_29 : total 29 (slab 28 10000 6659 3 1 1) = 647680094471395 :=
  total_step loc6659_311_28 loc6659_311_s28
private theorem loc6659_311_s29 : slab 28 10000 6659 3 1 1 29 = 19727056837348 := by decide +kernel
private theorem loc6659_311_30 : total 30 (slab 28 10000 6659 3 1 1) = 667407151308743 :=
  total_step loc6659_311_29 loc6659_311_s29
private theorem loc6659_311_s30 : slab 28 10000 6659 3 1 1 30 = 1557116367313 := by decide +kernel
private theorem loc6659_311_31 : total 31 (slab 28 10000 6659 3 1 1) = 668964267676056 :=
  total_step loc6659_311_30 loc6659_311_s30
private theorem loc6659_311_s31 : slab 28 10000 6659 3 1 1 31 = 349340156445 := by decide +kernel
private theorem loc6659_311_32 : total 32 (slab 28 10000 6659 3 1 1) = 669313607832501 :=
  total_step loc6659_311_31 loc6659_311_s31
private theorem loc6659_311_s32 : slab 28 10000 6659 3 1 1 32 = 121494019002 := by decide +kernel
private theorem loc6659_311_33 : total 33 (slab 28 10000 6659 3 1 1) = 669435101851503 :=
  total_step loc6659_311_32 loc6659_311_s32
private theorem loc6659_311_s33 : slab 28 10000 6659 3 1 1 33 = 52910734427 := by decide +kernel
private theorem loc6659_311_34 : total 34 (slab 28 10000 6659 3 1 1) = 669488012585930 :=
  total_step loc6659_311_33 loc6659_311_s33
private theorem loc6659_311_s34 : slab 28 10000 6659 3 1 1 34 = 26596173114 := by decide +kernel
private theorem loc6659_311_35 : total 35 (slab 28 10000 6659 3 1 1) = 669514608759044 :=
  total_step loc6659_311_34 loc6659_311_s34
private theorem loc6659_311_s35 : slab 28 10000 6659 3 1 1 35 = 14786125564 := by decide +kernel
private theorem loc6659_311_36 : total 36 (slab 28 10000 6659 3 1 1) = 669529394884608 :=
  total_step loc6659_311_35 loc6659_311_s35
private theorem loc6659_311_s36 : slab 28 10000 6659 3 1 1 36 = 8858261918 := by decide +kernel
private theorem loc6659_311_37 : total 37 (slab 28 10000 6659 3 1 1) = 669538253146526 :=
  total_step loc6659_311_36 loc6659_311_s36
private theorem loc6659_311_s37 : slab 28 10000 6659 3 1 1 37 = 5621429703 := by decide +kernel
private theorem loc6659_311_38 : total 38 (slab 28 10000 6659 3 1 1) = 669543874576229 :=
  total_step loc6659_311_37 loc6659_311_s37
private theorem loc6659_311_s38 : slab 28 10000 6659 3 1 1 38 = 3733877902 := by decide +kernel
private theorem loc6659_311_39 : total 39 (slab 28 10000 6659 3 1 1) = 669547608454131 :=
  total_step loc6659_311_38 loc6659_311_s38
private theorem loc6659_311_s39 : slab 28 10000 6659 3 1 1 39 = 2573496668 := by decide +kernel
private theorem loc6659_311_40 : total 40 (slab 28 10000 6659 3 1 1) = 669550181950799 :=
  total_step loc6659_311_39 loc6659_311_s39
private theorem loc6659_311_s40 : slab 28 10000 6659 3 1 1 40 = 1828577399 := by decide +kernel
private theorem loc6659_311_41 : total 41 (slab 28 10000 6659 3 1 1) = 669552010528198 :=
  total_step loc6659_311_40 loc6659_311_s40
private theorem loc6659_311_s41 : slab 28 10000 6659 3 1 1 41 = 1332763242 := by decide +kernel
private theorem loc6659_311_42 : total 42 (slab 28 10000 6659 3 1 1) = 669553343291440 :=
  total_step loc6659_311_41 loc6659_311_s41
private theorem loc6659_311_s42 : slab 28 10000 6659 3 1 1 42 = 992493361 := by decide +kernel
private theorem loc6659_311_43 : total 43 (slab 28 10000 6659 3 1 1) = 669554335784801 :=
  total_step loc6659_311_42 loc6659_311_s42
private theorem loc6659_311_s43 : slab 28 10000 6659 3 1 1 43 = 752767527 := by decide +kernel
private theorem loc6659_311_44 : total 44 (slab 28 10000 6659 3 1 1) = 669555088552328 :=
  total_step loc6659_311_43 loc6659_311_s43
private theorem loc6659_311_s44 : slab 28 10000 6659 3 1 1 44 = 580005623 := by decide +kernel
private theorem loc6659_311_45 : total 45 (slab 28 10000 6659 3 1 1) = 669555668557951 :=
  total_step loc6659_311_44 loc6659_311_s44
private theorem loc6659_311_s45 : slab 28 10000 6659 3 1 1 45 = 453020667 := by decide +kernel
private theorem loc6659_311_46 : total 46 (slab 28 10000 6659 3 1 1) = 669556121578618 :=
  total_step loc6659_311_45 loc6659_311_s45
private theorem loc6659_311_s46 : slab 28 10000 6659 3 1 1 46 = 358055775 := by decide +kernel
private theorem loc6659_311_47 : total 47 (slab 28 10000 6659 3 1 1) = 669556479634393 :=
  total_step loc6659_311_46 loc6659_311_s46
private theorem loc6659_311_s47 : slab 28 10000 6659 3 1 1 47 = 285948183 := by decide +kernel
private theorem loc6659_311_48 : total 48 (slab 28 10000 6659 3 1 1) = 669556765582576 :=
  total_step loc6659_311_47 loc6659_311_s47
private theorem loc6659_311_s48 : slab 28 10000 6659 3 1 1 48 = 230455715 := by decide +kernel
private theorem loc6659_311_49 : total 49 (slab 28 10000 6659 3 1 1) = 669556996038291 :=
  total_step loc6659_311_48 loc6659_311_s48
private theorem loc6659_311_s49 : slab 28 10000 6659 3 1 1 49 = 187238036 := by decide +kernel
private theorem loc6659_311_50 : total 50 (slab 28 10000 6659 3 1 1) = 669557183276327 :=
  total_step loc6659_311_49 loc6659_311_s49
private theorem loc6659_311_s50 : slab 28 10000 6659 3 1 1 50 = 153221790 := by decide +kernel
private theorem loc6659_311_51 : total 51 (slab 28 10000 6659 3 1 1) = 669557336498117 :=
  total_step loc6659_311_50 loc6659_311_s50
private theorem loc6659_311_s51 : slab 28 10000 6659 3 1 1 51 = 126194010 := by decide +kernel
private theorem loc6659_311_52 : total 52 (slab 28 10000 6659 3 1 1) = 669557462692127 :=
  total_step loc6659_311_51 loc6659_311_s51
private theorem loc6659_311_s52 : slab 28 10000 6659 3 1 1 52 = 104536876 := by decide +kernel
private theorem loc6659_311_53 : total 53 (slab 28 10000 6659 3 1 1) = 669557567229003 :=
  total_step loc6659_311_52 loc6659_311_s52
private theorem loc6659_311_s53 : slab 28 10000 6659 3 1 1 53 = 87051343 := by decide +kernel
private theorem loc6659_311_54 : total 54 (slab 28 10000 6659 3 1 1) = 669557654280346 :=
  total_step loc6659_311_53 loc6659_311_s53
private theorem loc6659_311_s54 : slab 28 10000 6659 3 1 1 54 = 72837231 := by decide +kernel
private theorem loc6659_311_55 : total 55 (slab 28 10000 6659 3 1 1) = 669557727117577 :=
  total_step loc6659_311_54 loc6659_311_s54
private theorem loc6659_311_s55 : slab 28 10000 6659 3 1 1 55 = 61210963 := by decide +kernel
private theorem loc6659_311_56 : total 56 (slab 28 10000 6659 3 1 1) = 669557788328540 :=
  total_step loc6659_311_55 loc6659_311_s55
private theorem loc6659_311_s56 : slab 28 10000 6659 3 1 1 56 = 51648074 := by decide +kernel
private theorem loc6659_311_57 : total 57 (slab 28 10000 6659 3 1 1) = 669557839976614 :=
  total_step loc6659_311_56 loc6659_311_s56
private theorem loc6659_311_part : part 28 10000 6659 3 1 1 = 669557839976614 := loc6659_311_57
theorem loc6659_31 : units 28 10000 6659 3 1 = 725197375056824 := by
  rw [units,loc6659_310_part,loc6659_311_part]

private theorem loc6659_600_0 : total 0 (slab 10 10000 6659 6 0 0) = 0 := rfl
private theorem loc6659_600_s0 : slab 10 10000 6659 6 0 0 0 = 15492 := by decide +kernel
private theorem loc6659_600_1 : total 1 (slab 10 10000 6659 6 0 0) = 15492 :=
  total_step loc6659_600_0 loc6659_600_s0
private theorem loc6659_600_s1 : slab 10 10000 6659 6 0 0 1 = 45557 := by decide +kernel
private theorem loc6659_600_2 : total 2 (slab 10 10000 6659 6 0 0) = 61049 :=
  total_step loc6659_600_1 loc6659_600_s1
private theorem loc6659_600_s2 : slab 10 10000 6659 6 0 0 2 = 149863 := by decide +kernel
private theorem loc6659_600_3 : total 3 (slab 10 10000 6659 6 0 0) = 210912 :=
  total_step loc6659_600_2 loc6659_600_s2
private theorem loc6659_600_s3 : slab 10 10000 6659 6 0 0 3 = 572894 := by decide +kernel
private theorem loc6659_600_4 : total 4 (slab 10 10000 6659 6 0 0) = 783806 :=
  total_step loc6659_600_3 loc6659_600_s3
private theorem loc6659_600_s4 : slab 10 10000 6659 6 0 0 4 = 2681552 := by decide +kernel
private theorem loc6659_600_5 : total 5 (slab 10 10000 6659 6 0 0) = 3465358 :=
  total_step loc6659_600_4 loc6659_600_s4
private theorem loc6659_600_s5 : slab 10 10000 6659 6 0 0 5 = 16615175 := by decide +kernel
private theorem loc6659_600_6 : total 6 (slab 10 10000 6659 6 0 0) = 20080533 :=
  total_step loc6659_600_5 loc6659_600_s5
private theorem loc6659_600_s6 : slab 10 10000 6659 6 0 0 6 = 155174151 := by decide +kernel
private theorem loc6659_600_7 : total 7 (slab 10 10000 6659 6 0 0) = 175254684 :=
  total_step loc6659_600_6 loc6659_600_s6
private theorem loc6659_600_s7 : slab 10 10000 6659 6 0 0 7 = 2828632315 := by decide +kernel
private theorem loc6659_600_8 : total 8 (slab 10 10000 6659 6 0 0) = 3003886999 :=
  total_step loc6659_600_7 loc6659_600_s7
private theorem loc6659_600_s8 : slab 10 10000 6659 6 0 0 8 = 199029119676 := by decide +kernel
private theorem loc6659_600_9 : total 9 (slab 10 10000 6659 6 0 0) = 202033006675 :=
  total_step loc6659_600_8 loc6659_600_s8
private theorem loc6659_600_s9 : slab 10 10000 6659 6 0 0 9 = 200454403232775 := by decide +kernel
private theorem loc6659_600_10 : total 10 (slab 10 10000 6659 6 0 0) = 200656436239450 :=
  total_step loc6659_600_9 loc6659_600_s9
private theorem loc6659_600_s10 : slab 10 10000 6659 6 0 0 10 = 200779769793896 := by decide +kernel
private theorem loc6659_600_11 : total 11 (slab 10 10000 6659 6 0 0) = 401436206033346 :=
  total_step loc6659_600_10 loc6659_600_s10
private theorem loc6659_600_s11 : slab 10 10000 6659 6 0 0 11 = 200454403232775 := by decide +kernel
private theorem loc6659_600_12 : total 12 (slab 10 10000 6659 6 0 0) = 601890609266121 :=
  total_step loc6659_600_11 loc6659_600_s11
private theorem loc6659_600_s12 : slab 10 10000 6659 6 0 0 12 = 199029119676 := by decide +kernel
private theorem loc6659_600_13 : total 13 (slab 10 10000 6659 6 0 0) = 602089638385797 :=
  total_step loc6659_600_12 loc6659_600_s12
private theorem loc6659_600_s13 : slab 10 10000 6659 6 0 0 13 = 2828632315 := by decide +kernel
private theorem loc6659_600_14 : total 14 (slab 10 10000 6659 6 0 0) = 602092467018112 :=
  total_step loc6659_600_13 loc6659_600_s13
private theorem loc6659_600_s14 : slab 10 10000 6659 6 0 0 14 = 155174151 := by decide +kernel
private theorem loc6659_600_15 : total 15 (slab 10 10000 6659 6 0 0) = 602092622192263 :=
  total_step loc6659_600_14 loc6659_600_s14
private theorem loc6659_600_s15 : slab 10 10000 6659 6 0 0 15 = 16615175 := by decide +kernel
private theorem loc6659_600_16 : total 16 (slab 10 10000 6659 6 0 0) = 602092638807438 :=
  total_step loc6659_600_15 loc6659_600_s15
private theorem loc6659_600_s16 : slab 10 10000 6659 6 0 0 16 = 2681552 := by decide +kernel
private theorem loc6659_600_17 : total 17 (slab 10 10000 6659 6 0 0) = 602092641488990 :=
  total_step loc6659_600_16 loc6659_600_s16
private theorem loc6659_600_s17 : slab 10 10000 6659 6 0 0 17 = 572894 := by decide +kernel
private theorem loc6659_600_18 : total 18 (slab 10 10000 6659 6 0 0) = 602092642061884 :=
  total_step loc6659_600_17 loc6659_600_s17
private theorem loc6659_600_s18 : slab 10 10000 6659 6 0 0 18 = 149863 := by decide +kernel
private theorem loc6659_600_19 : total 19 (slab 10 10000 6659 6 0 0) = 602092642211747 :=
  total_step loc6659_600_18 loc6659_600_s18
private theorem loc6659_600_s19 : slab 10 10000 6659 6 0 0 19 = 45557 := by decide +kernel
private theorem loc6659_600_20 : total 20 (slab 10 10000 6659 6 0 0) = 602092642257304 :=
  total_step loc6659_600_19 loc6659_600_s19
private theorem loc6659_600_s20 : slab 10 10000 6659 6 0 0 20 = 15492 := by decide +kernel
private theorem loc6659_600_21 : total 21 (slab 10 10000 6659 6 0 0) = 602092642272796 :=
  total_step loc6659_600_20 loc6659_600_s20
private theorem loc6659_600_part : part 10 10000 6659 6 0 0 = 602092642272796 := loc6659_600_21
private theorem loc6659_601_0 : total 0 (slab 10 10000 6659 6 0 1) = 0 := rfl
private theorem loc6659_601_s0 : slab 10 10000 6659 6 0 1 0 = 22078 := by decide +kernel
private theorem loc6659_601_1 : total 1 (slab 10 10000 6659 6 0 1) = 22078 :=
  total_step loc6659_601_0 loc6659_601_s0
private theorem loc6659_601_s1 : slab 10 10000 6659 6 0 1 1 = 66988 := by decide +kernel
private theorem loc6659_601_2 : total 2 (slab 10 10000 6659 6 0 1) = 89066 :=
  total_step loc6659_601_1 loc6659_601_s1
private theorem loc6659_601_s2 : slab 10 10000 6659 6 0 1 2 = 230210 := by decide +kernel
private theorem loc6659_601_3 : total 3 (slab 10 10000 6659 6 0 1) = 319276 :=
  total_step loc6659_601_2 loc6659_601_s2
private theorem loc6659_601_s3 : slab 10 10000 6659 6 0 1 3 = 934344 := by decide +kernel
private theorem loc6659_601_4 : total 4 (slab 10 10000 6659 6 0 1) = 1253620 :=
  total_step loc6659_601_3 loc6659_601_s3
private theorem loc6659_601_s4 : slab 10 10000 6659 6 0 1 4 = 4750450 := by decide +kernel
private theorem loc6659_601_5 : total 5 (slab 10 10000 6659 6 0 1) = 6004070 :=
  total_step loc6659_601_4 loc6659_601_s4
private theorem loc6659_601_s5 : slab 10 10000 6659 6 0 1 5 = 33098618 := by decide +kernel
private theorem loc6659_601_6 : total 6 (slab 10 10000 6659 6 0 1) = 39102688 :=
  total_step loc6659_601_5 loc6659_601_s5
private theorem loc6659_601_s6 : slab 10 10000 6659 6 0 1 6 = 366911674 := by decide +kernel
private theorem loc6659_601_7 : total 7 (slab 10 10000 6659 6 0 1) = 406014362 :=
  total_step loc6659_601_6 loc6659_601_s6
private theorem loc6659_601_s7 : slab 10 10000 6659 6 0 1 7 = 8384795822 := by decide +kernel
private theorem loc6659_601_8 : total 8 (slab 10 10000 6659 6 0 1) = 8790810184 :=
  total_step loc6659_601_7 loc6659_601_s7
private theorem loc6659_601_s8 : slab 10 10000 6659 6 0 1 8 = 577552905564 := by decide +kernel
private theorem loc6659_601_9 : total 9 (slab 10 10000 6659 6 0 1) = 586343715748 :=
  total_step loc6659_601_8 loc6659_601_s8
private theorem loc6659_601_s9 : slab 10 10000 6659 6 0 1 9 = 207219007529766 := by decide +kernel
private theorem loc6659_601_10 : total 10 (slab 10 10000 6659 6 0 1) = 207805351245514 :=
  total_step loc6659_601_9 loc6659_601_s9
private theorem loc6659_601_s10 : slab 10 10000 6659 6 0 1 10 = 402405571489416 := by decide +kernel
private theorem loc6659_601_11 : total 11 (slab 10 10000 6659 6 0 1) = 610210922734930 :=
  total_step loc6659_601_10 loc6659_601_s10
private theorem loc6659_601_s11 : slab 10 10000 6659 6 0 1 11 = 3693281980786 := by decide +kernel
private theorem loc6659_601_12 : total 12 (slab 10 10000 6659 6 0 1) = 613904204715716 :=
  total_step loc6659_601_11 loc6659_601_s11
private theorem loc6659_601_s12 : slab 10 10000 6659 6 0 1 12 = 29748293474 := by decide +kernel
private theorem loc6659_601_13 : total 13 (slab 10 10000 6659 6 0 1) = 613933953009190 :=
  total_step loc6659_601_12 loc6659_601_s12
private theorem loc6659_601_s13 : slab 10 10000 6659 6 0 1 13 = 944437278 := by decide +kernel
private theorem loc6659_601_14 : total 14 (slab 10 10000 6659 6 0 1) = 613934897446468 :=
  total_step loc6659_601_13 loc6659_601_s13
private theorem loc6659_601_s14 : slab 10 10000 6659 6 0 1 14 = 69396506 := by decide +kernel
private theorem loc6659_601_15 : total 15 (slab 10 10000 6659 6 0 1) = 613934966842974 :=
  total_step loc6659_601_14 loc6659_601_s14
private theorem loc6659_601_s15 : slab 10 10000 6659 6 0 1 15 = 8709728 := by decide +kernel
private theorem loc6659_601_16 : total 16 (slab 10 10000 6659 6 0 1) = 613934975552702 :=
  total_step loc6659_601_15 loc6659_601_s15
private theorem loc6659_601_s16 : slab 10 10000 6659 6 0 1 16 = 1560476 := by decide +kernel
private theorem loc6659_601_17 : total 17 (slab 10 10000 6659 6 0 1) = 613934977113178 :=
  total_step loc6659_601_16 loc6659_601_s16
private theorem loc6659_601_s17 : slab 10 10000 6659 6 0 1 17 = 358930 := by decide +kernel
private theorem loc6659_601_18 : total 18 (slab 10 10000 6659 6 0 1) = 613934977472108 :=
  total_step loc6659_601_17 loc6659_601_s17
private theorem loc6659_601_s18 : slab 10 10000 6659 6 0 1 18 = 99038 := by decide +kernel
private theorem loc6659_601_19 : total 19 (slab 10 10000 6659 6 0 1) = 613934977571146 :=
  total_step loc6659_601_18 loc6659_601_s18
private theorem loc6659_601_s19 : slab 10 10000 6659 6 0 1 19 = 31278 := by decide +kernel
private theorem loc6659_601_20 : total 20 (slab 10 10000 6659 6 0 1) = 613934977602424 :=
  total_step loc6659_601_19 loc6659_601_s19
private theorem loc6659_601_s20 : slab 10 10000 6659 6 0 1 20 = 10928 := by decide +kernel
private theorem loc6659_601_21 : total 21 (slab 10 10000 6659 6 0 1) = 613934977613352 :=
  total_step loc6659_601_20 loc6659_601_s20
private theorem loc6659_601_part : part 10 10000 6659 6 0 1 = 613934977613352 := loc6659_601_21
theorem loc6659_60 : units 10 10000 6659 6 0 = 1216027619886148 := by
  rw [units,loc6659_600_part,loc6659_601_part]

private theorem loc6659_610_0 : total 0 (slab 10 10000 6659 6 1 0) = 0 := rfl
private theorem loc6659_610_s0 : slab 10 10000 6659 6 1 0 0 = 1838 := by decide +kernel
private theorem loc6659_610_1 : total 1 (slab 10 10000 6659 6 1 0) = 1838 :=
  total_step loc6659_610_0 loc6659_610_s0
private theorem loc6659_610_s1 : slab 10 10000 6659 6 1 0 1 = 5578 := by decide +kernel
private theorem loc6659_610_2 : total 2 (slab 10 10000 6659 6 1 0) = 7416 :=
  total_step loc6659_610_1 loc6659_610_s1
private theorem loc6659_610_s2 : slab 10 10000 6659 6 1 0 2 = 18626 := by decide +kernel
private theorem loc6659_610_3 : total 3 (slab 10 10000 6659 6 1 0) = 26042 :=
  total_step loc6659_610_2 loc6659_610_s2
private theorem loc6659_610_s3 : slab 10 10000 6659 6 1 0 3 = 71550 := by decide +kernel
private theorem loc6659_610_4 : total 4 (slab 10 10000 6659 6 1 0) = 97592 :=
  total_step loc6659_610_3 loc6659_610_s3
private theorem loc6659_610_s4 : slab 10 10000 6659 6 1 0 4 = 335330 := by decide +kernel
private theorem loc6659_610_5 : total 5 (slab 10 10000 6659 6 1 0) = 432922 :=
  total_step loc6659_610_4 loc6659_610_s4
private theorem loc6659_610_s5 : slab 10 10000 6659 6 1 0 5 = 2072624 := by decide +kernel
private theorem loc6659_610_6 : total 6 (slab 10 10000 6659 6 1 0) = 2505546 :=
  total_step loc6659_610_5 loc6659_610_s5
private theorem loc6659_610_s6 : slab 10 10000 6659 6 1 0 6 = 18864888 := by decide +kernel
private theorem loc6659_610_7 : total 7 (slab 10 10000 6659 6 1 0) = 21370434 :=
  total_step loc6659_610_6 loc6659_610_s6
private theorem loc6659_610_s7 : slab 10 10000 6659 6 1 0 7 = 286268640 := by decide +kernel
private theorem loc6659_610_8 : total 8 (slab 10 10000 6659 6 1 0) = 307639074 :=
  total_step loc6659_610_7 loc6659_610_s7
private theorem loc6659_610_s8 : slab 10 10000 6659 6 1 0 8 = 7335034104 := by decide +kernel
private theorem loc6659_610_9 : total 9 (slab 10 10000 6659 6 1 0) = 7642673178 :=
  total_step loc6659_610_8 loc6659_610_s8
private theorem loc6659_610_s9 : slab 10 10000 6659 6 1 0 9 = 189699644254 := by decide +kernel
private theorem loc6659_610_10 : total 10 (slab 10 10000 6659 6 1 0) = 197342317432 :=
  total_step loc6659_610_9 loc6659_610_s9
private theorem loc6659_610_s10 : slab 10 10000 6659 6 1 0 10 = 1024920256260 := by decide +kernel
private theorem loc6659_610_11 : total 11 (slab 10 10000 6659 6 1 0) = 1222262573692 :=
  total_step loc6659_610_10 loc6659_610_s10
private theorem loc6659_610_s11 : slab 10 10000 6659 6 1 0 11 = 189699644254 := by decide +kernel
private theorem loc6659_610_12 : total 12 (slab 10 10000 6659 6 1 0) = 1411962217946 :=
  total_step loc6659_610_11 loc6659_610_s11
private theorem loc6659_610_s12 : slab 10 10000 6659 6 1 0 12 = 7335034104 := by decide +kernel
private theorem loc6659_610_13 : total 13 (slab 10 10000 6659 6 1 0) = 1419297252050 :=
  total_step loc6659_610_12 loc6659_610_s12
private theorem loc6659_610_s13 : slab 10 10000 6659 6 1 0 13 = 286268640 := by decide +kernel
private theorem loc6659_610_14 : total 14 (slab 10 10000 6659 6 1 0) = 1419583520690 :=
  total_step loc6659_610_13 loc6659_610_s13
private theorem loc6659_610_s14 : slab 10 10000 6659 6 1 0 14 = 18864888 := by decide +kernel
private theorem loc6659_610_15 : total 15 (slab 10 10000 6659 6 1 0) = 1419602385578 :=
  total_step loc6659_610_14 loc6659_610_s14
private theorem loc6659_610_s15 : slab 10 10000 6659 6 1 0 15 = 2072624 := by decide +kernel
private theorem loc6659_610_16 : total 16 (slab 10 10000 6659 6 1 0) = 1419604458202 :=
  total_step loc6659_610_15 loc6659_610_s15
private theorem loc6659_610_s16 : slab 10 10000 6659 6 1 0 16 = 335330 := by decide +kernel
private theorem loc6659_610_17 : total 17 (slab 10 10000 6659 6 1 0) = 1419604793532 :=
  total_step loc6659_610_16 loc6659_610_s16
private theorem loc6659_610_s17 : slab 10 10000 6659 6 1 0 17 = 71550 := by decide +kernel
private theorem loc6659_610_18 : total 18 (slab 10 10000 6659 6 1 0) = 1419604865082 :=
  total_step loc6659_610_17 loc6659_610_s17
private theorem loc6659_610_s18 : slab 10 10000 6659 6 1 0 18 = 18626 := by decide +kernel
private theorem loc6659_610_19 : total 19 (slab 10 10000 6659 6 1 0) = 1419604883708 :=
  total_step loc6659_610_18 loc6659_610_s18
private theorem loc6659_610_s19 : slab 10 10000 6659 6 1 0 19 = 5578 := by decide +kernel
private theorem loc6659_610_20 : total 20 (slab 10 10000 6659 6 1 0) = 1419604889286 :=
  total_step loc6659_610_19 loc6659_610_s19
private theorem loc6659_610_s20 : slab 10 10000 6659 6 1 0 20 = 1838 := by decide +kernel
private theorem loc6659_610_21 : total 21 (slab 10 10000 6659 6 1 0) = 1419604891124 :=
  total_step loc6659_610_20 loc6659_610_s20
private theorem loc6659_610_part : part 10 10000 6659 6 1 0 = 1419604891124 := loc6659_610_21
private theorem loc6659_611_0 : total 0 (slab 10 10000 6659 6 1 1) = 0 := rfl
private theorem loc6659_611_s0 : slab 10 10000 6659 6 1 1 0 = 2622 := by decide +kernel
private theorem loc6659_611_1 : total 1 (slab 10 10000 6659 6 1 1) = 2622 :=
  total_step loc6659_611_0 loc6659_611_s0
private theorem loc6659_611_s1 : slab 10 10000 6659 6 1 1 1 = 8258 := by decide +kernel
private theorem loc6659_611_2 : total 2 (slab 10 10000 6659 6 1 1) = 10880 :=
  total_step loc6659_611_1 loc6659_611_s1
private theorem loc6659_611_s2 : slab 10 10000 6659 6 1 1 2 = 28678 := by decide +kernel
private theorem loc6659_611_3 : total 3 (slab 10 10000 6659 6 1 1) = 39558 :=
  total_step loc6659_611_2 loc6659_611_s2
private theorem loc6659_611_s3 : slab 10 10000 6659 6 1 1 3 = 116782 := by decide +kernel
private theorem loc6659_611_4 : total 4 (slab 10 10000 6659 6 1 1) = 156340 :=
  total_step loc6659_611_3 loc6659_611_s3
private theorem loc6659_611_s4 : slab 10 10000 6659 6 1 1 4 = 594702 := by decide +kernel
private theorem loc6659_611_5 : total 5 (slab 10 10000 6659 6 1 1) = 751042 :=
  total_step loc6659_611_4 loc6659_611_s4
private theorem loc6659_611_s5 : slab 10 10000 6659 6 1 1 5 = 4169664 := by decide +kernel
private theorem loc6659_611_6 : total 6 (slab 10 10000 6659 6 1 1) = 4920706 :=
  total_step loc6659_611_5 loc6659_611_s5
private theorem loc6659_611_s6 : slab 10 10000 6659 6 1 1 6 = 48530542 := by decide +kernel
private theorem loc6659_611_7 : total 7 (slab 10 10000 6659 6 1 1) = 53451248 :=
  total_step loc6659_611_6 loc6659_611_s6
private theorem loc6659_611_s7 : slab 10 10000 6659 6 1 1 7 = 1430356976 := by decide +kernel
private theorem loc6659_611_8 : total 8 (slab 10 10000 6659 6 1 1) = 1483808224 :=
  total_step loc6659_611_7 loc6659_611_s7
private theorem loc6659_611_s8 : slab 10 10000 6659 6 1 1 8 = 190074616424 := by decide +kernel
private theorem loc6659_611_9 : total 9 (slab 10 10000 6659 6 1 1) = 191558424648 :=
  total_step loc6659_611_8 loc6659_611_s8
private theorem loc6659_611_s9 : slab 10 10000 6659 6 1 1 9 = 204223156255818 := by decide +kernel
private theorem loc6659_611_10 : total 10 (slab 10 10000 6659 6 1 1) = 204414714680466 :=
  total_step loc6659_611_9 loc6659_611_s9
private theorem loc6659_611_s10 : slab 10 10000 6659 6 1 1 10 = 402347286465044 := by decide +kernel
private theorem loc6659_611_11 : total 11 (slab 10 10000 6659 6 1 1) = 606762001145510 :=
  total_step loc6659_611_10 loc6659_611_s10
private theorem loc6659_611_s11 : slab 10 10000 6659 6 1 1 11 = 1754451922392 := by decide +kernel
private theorem loc6659_611_12 : total 12 (slab 10 10000 6659 6 1 1) = 608516453067902 :=
  total_step loc6659_611_11 loc6659_611_s11
private theorem loc6659_611_s12 : slab 10 10000 6659 6 1 1 12 = 6027371054 := by decide +kernel
private theorem loc6659_611_13 : total 13 (slab 10 10000 6659 6 1 1) = 608522480438956 :=
  total_step loc6659_611_12 loc6659_611_s12
private theorem loc6659_611_s13 : slab 10 10000 6659 6 1 1 13 = 131122704 := by decide +kernel
private theorem loc6659_611_14 : total 14 (slab 10 10000 6659 6 1 1) = 608522611561660 :=
  total_step loc6659_611_13 loc6659_611_s13
private theorem loc6659_611_s14 : slab 10 10000 6659 6 1 1 14 = 8806350 := by decide +kernel
private theorem loc6659_611_15 : total 15 (slab 10 10000 6659 6 1 1) = 608522620368010 :=
  total_step loc6659_611_14 loc6659_611_s14
private theorem loc6659_611_s15 : slab 10 10000 6659 6 1 1 15 = 1091356 := by decide +kernel
private theorem loc6659_611_16 : total 16 (slab 10 10000 6659 6 1 1) = 608522621459366 :=
  total_step loc6659_611_15 loc6659_611_s15
private theorem loc6659_611_s16 : slab 10 10000 6659 6 1 1 16 = 195140 := by decide +kernel
private theorem loc6659_611_17 : total 17 (slab 10 10000 6659 6 1 1) = 608522621654506 :=
  total_step loc6659_611_16 loc6659_611_s16
private theorem loc6659_611_s17 : slab 10 10000 6659 6 1 1 17 = 44784 := by decide +kernel
private theorem loc6659_611_18 : total 18 (slab 10 10000 6659 6 1 1) = 608522621699290 :=
  total_step loc6659_611_17 loc6659_611_s17
private theorem loc6659_611_s18 : slab 10 10000 6659 6 1 1 18 = 12270 := by decide +kernel
private theorem loc6659_611_19 : total 19 (slab 10 10000 6659 6 1 1) = 608522621711560 :=
  total_step loc6659_611_18 loc6659_611_s18
private theorem loc6659_611_s19 : slab 10 10000 6659 6 1 1 19 = 3794 := by decide +kernel
private theorem loc6659_611_20 : total 20 (slab 10 10000 6659 6 1 1) = 608522621715354 :=
  total_step loc6659_611_19 loc6659_611_s19
private theorem loc6659_611_s20 : slab 10 10000 6659 6 1 1 20 = 1252 := by decide +kernel
private theorem loc6659_611_21 : total 21 (slab 10 10000 6659 6 1 1) = 608522621716606 :=
  total_step loc6659_611_20 loc6659_611_s20
private theorem loc6659_611_part : part 10 10000 6659 6 1 1 = 608522621716606 := loc6659_611_21
theorem loc6659_61 : units 10 10000 6659 6 1 = 609942226607730 := by
  rw [units,loc6659_610_part,loc6659_611_part]

end LJ.Exact
