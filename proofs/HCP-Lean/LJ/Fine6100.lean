import LJ.Step
import LJ.FineCode

namespace LJ.Ewald.Code
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fine6100_0 : Exact.total 0 (slab 34 6 1 false 0) = 0 := rfl

private theorem fine6100s0 : slab 34 6 1 false 0 0 = 91858 := by decide +kernel
private theorem fine6100_1 : Exact.total 1 (slab 34 6 1 false 0) = 91858 :=
  Exact.total_step fine6100_0 fine6100s0

private theorem fine6100s1 : slab 34 6 1 false 0 1 = 125456 := by decide +kernel
private theorem fine6100_2 : Exact.total 2 (slab 34 6 1 false 0) = 217314 :=
  Exact.total_step fine6100_1 fine6100s1

private theorem fine6100s2 : slab 34 6 1 false 0 2 = 172570 := by decide +kernel
private theorem fine6100_3 : Exact.total 3 (slab 34 6 1 false 0) = 389884 :=
  Exact.total_step fine6100_2 fine6100s2

private theorem fine6100s3 : slab 34 6 1 false 0 3 = 239208 := by decide +kernel
private theorem fine6100_4 : Exact.total 4 (slab 34 6 1 false 0) = 629092 :=
  Exact.total_step fine6100_3 fine6100s3

private theorem fine6100s4 : slab 34 6 1 false 0 4 = 334480 := by decide +kernel
private theorem fine6100_5 : Exact.total 5 (slab 34 6 1 false 0) = 963572 :=
  Exact.total_step fine6100_4 fine6100s4

private theorem fine6100s5 : slab 34 6 1 false 0 5 = 472442 := by decide +kernel
private theorem fine6100_6 : Exact.total 6 (slab 34 6 1 false 0) = 1436014 :=
  Exact.total_step fine6100_5 fine6100s5

private theorem fine6100s6 : slab 34 6 1 false 0 6 = 674350 := by decide +kernel
private theorem fine6100_7 : Exact.total 7 (slab 34 6 1 false 0) = 2110364 :=
  Exact.total_step fine6100_6 fine6100s6

private theorem fine6100s7 : slab 34 6 1 false 0 7 = 973850 := by decide +kernel
private theorem fine6100_8 : Exact.total 8 (slab 34 6 1 false 0) = 3084214 :=
  Exact.total_step fine6100_7 fine6100s7

private theorem fine6100s8 : slab 34 6 1 false 0 8 = 1424682 := by decide +kernel
private theorem fine6100_9 : Exact.total 9 (slab 34 6 1 false 0) = 4508896 :=
  Exact.total_step fine6100_8 fine6100s8

private theorem fine6100s9 : slab 34 6 1 false 0 9 = 2113852 := by decide +kernel
private theorem fine6100_10 : Exact.total 10 (slab 34 6 1 false 0) = 6622748 :=
  Exact.total_step fine6100_9 fine6100s9

private theorem fine6100s10 : slab 34 6 1 false 0 10 = 3185124 := by decide +kernel
private theorem fine6100_11 : Exact.total 11 (slab 34 6 1 false 0) = 9807872 :=
  Exact.total_step fine6100_10 fine6100s10

private theorem fine6100s11 : slab 34 6 1 false 0 11 = 4881136 := by decide +kernel
private theorem fine6100_12 : Exact.total 12 (slab 34 6 1 false 0) = 14689008 :=
  Exact.total_step fine6100_11 fine6100s11

private theorem fine6100s12 : slab 34 6 1 false 0 12 = 7620302 := by decide +kernel
private theorem fine6100_13 : Exact.total 13 (slab 34 6 1 false 0) = 22309310 :=
  Exact.total_step fine6100_12 fine6100s12

private theorem fine6100s13 : slab 34 6 1 false 0 13 = 12141900 := by decide +kernel
private theorem fine6100_14 : Exact.total 14 (slab 34 6 1 false 0) = 34451210 :=
  Exact.total_step fine6100_13 fine6100s13

private theorem fine6100s14 : slab 34 6 1 false 0 14 = 19786446 := by decide +kernel
private theorem fine6100_15 : Exact.total 15 (slab 34 6 1 false 0) = 54237656 :=
  Exact.total_step fine6100_14 fine6100s14

private theorem fine6100s15 : slab 34 6 1 false 0 15 = 33056398 := by decide +kernel
private theorem fine6100_16 : Exact.total 16 (slab 34 6 1 false 0) = 87294054 :=
  Exact.total_step fine6100_15 fine6100s15

private theorem fine6100s16 : slab 34 6 1 false 0 16 = 56773576 := by decide +kernel
private theorem fine6100_17 : Exact.total 17 (slab 34 6 1 false 0) = 144067630 :=
  Exact.total_step fine6100_16 fine6100s16

private theorem fine6100s17 : slab 34 6 1 false 0 17 = 100561374 := by decide +kernel
private theorem fine6100_18 : Exact.total 18 (slab 34 6 1 false 0) = 244629004 :=
  Exact.total_step fine6100_17 fine6100s17

private theorem fine6100s18 : slab 34 6 1 false 0 18 = 184395202 := by decide +kernel
private theorem fine6100_19 : Exact.total 19 (slab 34 6 1 false 0) = 429024206 :=
  Exact.total_step fine6100_18 fine6100s18

private theorem fine6100s19 : slab 34 6 1 false 0 19 = 351603344 := by decide +kernel
private theorem fine6100_20 : Exact.total 20 (slab 34 6 1 false 0) = 780627550 :=
  Exact.total_step fine6100_19 fine6100s19

private theorem fine6100s20 : slab 34 6 1 false 0 20 = 700961118 := by decide +kernel
private theorem fine6100_21 : Exact.total 21 (slab 34 6 1 false 0) = 1481588668 :=
  Exact.total_step fine6100_20 fine6100s20

private theorem fine6100s21 : slab 34 6 1 false 0 21 = 1470771684 := by decide +kernel
private theorem fine6100_22 : Exact.total 22 (slab 34 6 1 false 0) = 2952360352 :=
  Exact.total_step fine6100_21 fine6100s21

private theorem fine6100s22 : slab 34 6 1 false 0 22 = 3274677204 := by decide +kernel
private theorem fine6100_23 : Exact.total 23 (slab 34 6 1 false 0) = 6227037556 :=
  Exact.total_step fine6100_22 fine6100s22

private theorem fine6100s23 : slab 34 6 1 false 0 23 = 7817269646 := by decide +kernel
private theorem fine6100_24 : Exact.total 24 (slab 34 6 1 false 0) = 14044307202 :=
  Exact.total_step fine6100_23 fine6100s23

private theorem fine6100s24 : slab 34 6 1 false 0 24 = 20276003560 := by decide +kernel
private theorem fine6100_25 : Exact.total 25 (slab 34 6 1 false 0) = 34320310762 :=
  Exact.total_step fine6100_24 fine6100s24

private theorem fine6100s25 : slab 34 6 1 false 0 25 = 58151026348 := by decide +kernel
private theorem fine6100_26 : Exact.total 26 (slab 34 6 1 false 0) = 92471337110 :=
  Exact.total_step fine6100_25 fine6100s25

private theorem fine6100s26 : slab 34 6 1 false 0 26 = 188834805526 := by decide +kernel
private theorem fine6100_27 : Exact.total 27 (slab 34 6 1 false 0) = 281306142636 :=
  Exact.total_step fine6100_26 fine6100s26

private theorem fine6100s27 : slab 34 6 1 false 0 27 = 717782683316 := by decide +kernel
private theorem fine6100_28 : Exact.total 28 (slab 34 6 1 false 0) = 999088825952 :=
  Exact.total_step fine6100_27 fine6100s27

private theorem fine6100s28 : slab 34 6 1 false 0 28 = 3352391064178 := by decide +kernel
private theorem fine6100_29 : Exact.total 29 (slab 34 6 1 false 0) = 4351479890130 :=
  Exact.total_step fine6100_28 fine6100s28

private theorem fine6100s29 : slab 34 6 1 false 0 29 = 20702599968844 := by decide +kernel
private theorem fine6100_30 : Exact.total 30 (slab 34 6 1 false 0) = 25054079858974 :=
  Exact.total_step fine6100_29 fine6100s29

private theorem fine6100s30 : slab 34 6 1 false 0 30 = 188388670666406 := by decide +kernel
private theorem fine6100_31 : Exact.total 31 (slab 34 6 1 false 0) = 213442750525380 :=
  Exact.total_step fine6100_30 fine6100s30

private theorem fine6100s31 : slab 34 6 1 false 0 31 = 2857719304366078 := by decide +kernel
private theorem fine6100_32 : Exact.total 32 (slab 34 6 1 false 0) = 3071162054891458 :=
  Exact.total_step fine6100_31 fine6100s31

private theorem fine6100s32 : slab 34 6 1 false 0 32 = 73153560821628140 := by decide +kernel
private theorem fine6100_33 : Exact.total 33 (slab 34 6 1 false 0) = 76224722876519598 :=
  Exact.total_step fine6100_32 fine6100s32

private theorem fine6100s33 : slab 34 6 1 false 0 33 = 1888759472519798852 := by decide +kernel
private theorem fine6100_34 : Exact.total 34 (slab 34 6 1 false 0) = 1964984195396318450 :=
  Exact.total_step fine6100_33 fine6100s33

private theorem fine6100s34 : slab 34 6 1 false 0 34 = 10190124138686713080 := by decide +kernel
private theorem fine6100_35 : Exact.total 35 (slab 34 6 1 false 0) = 12155108334083031530 :=
  Exact.total_step fine6100_34 fine6100s34

private theorem fine6100s35 : slab 34 6 1 false 0 35 = 1888759472519798852 := by decide +kernel
private theorem fine6100_36 : Exact.total 36 (slab 34 6 1 false 0) = 14043867806602830382 :=
  Exact.total_step fine6100_35 fine6100s35

private theorem fine6100s36 : slab 34 6 1 false 0 36 = 73153560821628140 := by decide +kernel
private theorem fine6100_37 : Exact.total 37 (slab 34 6 1 false 0) = 14117021367424458522 :=
  Exact.total_step fine6100_36 fine6100s36

private theorem fine6100s37 : slab 34 6 1 false 0 37 = 2857719304366078 := by decide +kernel
private theorem fine6100_38 : Exact.total 38 (slab 34 6 1 false 0) = 14119879086728824600 :=
  Exact.total_step fine6100_37 fine6100s37

private theorem fine6100s38 : slab 34 6 1 false 0 38 = 188388670666406 := by decide +kernel
private theorem fine6100_39 : Exact.total 39 (slab 34 6 1 false 0) = 14120067475399491006 :=
  Exact.total_step fine6100_38 fine6100s38

private theorem fine6100s39 : slab 34 6 1 false 0 39 = 20702599968844 := by decide +kernel
private theorem fine6100_40 : Exact.total 40 (slab 34 6 1 false 0) = 14120088177999459850 :=
  Exact.total_step fine6100_39 fine6100s39

private theorem fine6100s40 : slab 34 6 1 false 0 40 = 3352391064178 := by decide +kernel
private theorem fine6100_41 : Exact.total 41 (slab 34 6 1 false 0) = 14120091530390524028 :=
  Exact.total_step fine6100_40 fine6100s40

private theorem fine6100s41 : slab 34 6 1 false 0 41 = 717782683316 := by decide +kernel
private theorem fine6100_42 : Exact.total 42 (slab 34 6 1 false 0) = 14120092248173207344 :=
  Exact.total_step fine6100_41 fine6100s41

private theorem fine6100s42 : slab 34 6 1 false 0 42 = 188834805526 := by decide +kernel
private theorem fine6100_43 : Exact.total 43 (slab 34 6 1 false 0) = 14120092437008012870 :=
  Exact.total_step fine6100_42 fine6100s42

private theorem fine6100s43 : slab 34 6 1 false 0 43 = 58151026348 := by decide +kernel
private theorem fine6100_44 : Exact.total 44 (slab 34 6 1 false 0) = 14120092495159039218 :=
  Exact.total_step fine6100_43 fine6100s43

private theorem fine6100s44 : slab 34 6 1 false 0 44 = 20276003560 := by decide +kernel
private theorem fine6100_45 : Exact.total 45 (slab 34 6 1 false 0) = 14120092515435042778 :=
  Exact.total_step fine6100_44 fine6100s44

private theorem fine6100s45 : slab 34 6 1 false 0 45 = 7817269646 := by decide +kernel
private theorem fine6100_46 : Exact.total 46 (slab 34 6 1 false 0) = 14120092523252312424 :=
  Exact.total_step fine6100_45 fine6100s45

private theorem fine6100s46 : slab 34 6 1 false 0 46 = 3274677204 := by decide +kernel
private theorem fine6100_47 : Exact.total 47 (slab 34 6 1 false 0) = 14120092526526989628 :=
  Exact.total_step fine6100_46 fine6100s46

private theorem fine6100s47 : slab 34 6 1 false 0 47 = 1470771684 := by decide +kernel
private theorem fine6100_48 : Exact.total 48 (slab 34 6 1 false 0) = 14120092527997761312 :=
  Exact.total_step fine6100_47 fine6100s47

private theorem fine6100s48 : slab 34 6 1 false 0 48 = 700961118 := by decide +kernel
private theorem fine6100_49 : Exact.total 49 (slab 34 6 1 false 0) = 14120092528698722430 :=
  Exact.total_step fine6100_48 fine6100s48

private theorem fine6100s49 : slab 34 6 1 false 0 49 = 351603344 := by decide +kernel
private theorem fine6100_50 : Exact.total 50 (slab 34 6 1 false 0) = 14120092529050325774 :=
  Exact.total_step fine6100_49 fine6100s49

private theorem fine6100s50 : slab 34 6 1 false 0 50 = 184395202 := by decide +kernel
private theorem fine6100_51 : Exact.total 51 (slab 34 6 1 false 0) = 14120092529234720976 :=
  Exact.total_step fine6100_50 fine6100s50

private theorem fine6100s51 : slab 34 6 1 false 0 51 = 100561374 := by decide +kernel
private theorem fine6100_52 : Exact.total 52 (slab 34 6 1 false 0) = 14120092529335282350 :=
  Exact.total_step fine6100_51 fine6100s51

private theorem fine6100s52 : slab 34 6 1 false 0 52 = 56773576 := by decide +kernel
private theorem fine6100_53 : Exact.total 53 (slab 34 6 1 false 0) = 14120092529392055926 :=
  Exact.total_step fine6100_52 fine6100s52

private theorem fine6100s53 : slab 34 6 1 false 0 53 = 33056398 := by decide +kernel
private theorem fine6100_54 : Exact.total 54 (slab 34 6 1 false 0) = 14120092529425112324 :=
  Exact.total_step fine6100_53 fine6100s53

private theorem fine6100s54 : slab 34 6 1 false 0 54 = 19786446 := by decide +kernel
private theorem fine6100_55 : Exact.total 55 (slab 34 6 1 false 0) = 14120092529444898770 :=
  Exact.total_step fine6100_54 fine6100s54

private theorem fine6100s55 : slab 34 6 1 false 0 55 = 12141900 := by decide +kernel
private theorem fine6100_56 : Exact.total 56 (slab 34 6 1 false 0) = 14120092529457040670 :=
  Exact.total_step fine6100_55 fine6100s55

private theorem fine6100s56 : slab 34 6 1 false 0 56 = 7620302 := by decide +kernel
private theorem fine6100_57 : Exact.total 57 (slab 34 6 1 false 0) = 14120092529464660972 :=
  Exact.total_step fine6100_56 fine6100s56

private theorem fine6100s57 : slab 34 6 1 false 0 57 = 4881136 := by decide +kernel
private theorem fine6100_58 : Exact.total 58 (slab 34 6 1 false 0) = 14120092529469542108 :=
  Exact.total_step fine6100_57 fine6100s57

private theorem fine6100s58 : slab 34 6 1 false 0 58 = 3185124 := by decide +kernel
private theorem fine6100_59 : Exact.total 59 (slab 34 6 1 false 0) = 14120092529472727232 :=
  Exact.total_step fine6100_58 fine6100s58

private theorem fine6100s59 : slab 34 6 1 false 0 59 = 2113852 := by decide +kernel
private theorem fine6100_60 : Exact.total 60 (slab 34 6 1 false 0) = 14120092529474841084 :=
  Exact.total_step fine6100_59 fine6100s59

private theorem fine6100s60 : slab 34 6 1 false 0 60 = 1424682 := by decide +kernel
private theorem fine6100_61 : Exact.total 61 (slab 34 6 1 false 0) = 14120092529476265766 :=
  Exact.total_step fine6100_60 fine6100s60

private theorem fine6100s61 : slab 34 6 1 false 0 61 = 973850 := by decide +kernel
private theorem fine6100_62 : Exact.total 62 (slab 34 6 1 false 0) = 14120092529477239616 :=
  Exact.total_step fine6100_61 fine6100s61

private theorem fine6100s62 : slab 34 6 1 false 0 62 = 674350 := by decide +kernel
private theorem fine6100_63 : Exact.total 63 (slab 34 6 1 false 0) = 14120092529477913966 :=
  Exact.total_step fine6100_62 fine6100s62

private theorem fine6100s63 : slab 34 6 1 false 0 63 = 472442 := by decide +kernel
private theorem fine6100_64 : Exact.total 64 (slab 34 6 1 false 0) = 14120092529478386408 :=
  Exact.total_step fine6100_63 fine6100s63

private theorem fine6100s64 : slab 34 6 1 false 0 64 = 334480 := by decide +kernel
private theorem fine6100_65 : Exact.total 65 (slab 34 6 1 false 0) = 14120092529478720888 :=
  Exact.total_step fine6100_64 fine6100s64

private theorem fine6100s65 : slab 34 6 1 false 0 65 = 239208 := by decide +kernel
private theorem fine6100_66 : Exact.total 66 (slab 34 6 1 false 0) = 14120092529478960096 :=
  Exact.total_step fine6100_65 fine6100s65

private theorem fine6100s66 : slab 34 6 1 false 0 66 = 172570 := by decide +kernel
private theorem fine6100_67 : Exact.total 67 (slab 34 6 1 false 0) = 14120092529479132666 :=
  Exact.total_step fine6100_66 fine6100s66

private theorem fine6100s67 : slab 34 6 1 false 0 67 = 125456 := by decide +kernel
private theorem fine6100_68 : Exact.total 68 (slab 34 6 1 false 0) = 14120092529479258122 :=
  Exact.total_step fine6100_67 fine6100s67

private theorem fine6100s68 : slab 34 6 1 false 0 68 = 91858 := by decide +kernel
private theorem fine6100_69 : Exact.total 69 (slab 34 6 1 false 0) = 14120092529479349980 :=
  Exact.total_step fine6100_68 fine6100s68

theorem fine6100 : part 34 6 1 false 0 = 14120092529479349980 := fine6100_69

end LJ.Ewald.Code
