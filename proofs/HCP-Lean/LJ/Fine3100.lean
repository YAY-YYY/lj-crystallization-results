import LJ.Step
import LJ.FineCode

namespace LJ.Ewald.Code
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fine3100_0 : Exact.total 0 (slab 34 3 1 false 0) = 0 := rfl

private theorem fine3100s0 : slab 34 3 1 false 0 0 = 0 := by decide +kernel
private theorem fine3100_1 : Exact.total 1 (slab 34 3 1 false 0) = 0 :=
  Exact.total_step fine3100_0 fine3100s0

private theorem fine3100s1 : slab 34 3 1 false 0 1 = 0 := by decide +kernel
private theorem fine3100_2 : Exact.total 2 (slab 34 3 1 false 0) = 0 :=
  Exact.total_step fine3100_1 fine3100s1

private theorem fine3100s2 : slab 34 3 1 false 0 2 = 0 := by decide +kernel
private theorem fine3100_3 : Exact.total 3 (slab 34 3 1 false 0) = 0 :=
  Exact.total_step fine3100_2 fine3100s2

private theorem fine3100s3 : slab 34 3 1 false 0 3 = 0 := by decide +kernel
private theorem fine3100_4 : Exact.total 4 (slab 34 3 1 false 0) = 0 :=
  Exact.total_step fine3100_3 fine3100s3

private theorem fine3100s4 : slab 34 3 1 false 0 4 = 0 := by decide +kernel
private theorem fine3100_5 : Exact.total 5 (slab 34 3 1 false 0) = 0 :=
  Exact.total_step fine3100_4 fine3100s4

private theorem fine3100s5 : slab 34 3 1 false 0 5 = 0 := by decide +kernel
private theorem fine3100_6 : Exact.total 6 (slab 34 3 1 false 0) = 0 :=
  Exact.total_step fine3100_5 fine3100s5

private theorem fine3100s6 : slab 34 3 1 false 0 6 = 0 := by decide +kernel
private theorem fine3100_7 : Exact.total 7 (slab 34 3 1 false 0) = 0 :=
  Exact.total_step fine3100_6 fine3100s6

private theorem fine3100s7 : slab 34 3 1 false 0 7 = 0 := by decide +kernel
private theorem fine3100_8 : Exact.total 8 (slab 34 3 1 false 0) = 0 :=
  Exact.total_step fine3100_7 fine3100s7

private theorem fine3100s8 : slab 34 3 1 false 0 8 = 448 := by decide +kernel
private theorem fine3100_9 : Exact.total 9 (slab 34 3 1 false 0) = 448 :=
  Exact.total_step fine3100_8 fine3100s8

private theorem fine3100s9 : slab 34 3 1 false 0 9 = 6148 := by decide +kernel
private theorem fine3100_10 : Exact.total 10 (slab 34 3 1 false 0) = 6596 :=
  Exact.total_step fine3100_9 fine3100s9

private theorem fine3100s10 : slab 34 3 1 false 0 10 = 67690 := by decide +kernel
private theorem fine3100_11 : Exact.total 11 (slab 34 3 1 false 0) = 74286 :=
  Exact.total_step fine3100_10 fine3100s10

private theorem fine3100s11 : slab 34 3 1 false 0 11 = 670692 := by decide +kernel
private theorem fine3100_12 : Exact.total 12 (slab 34 3 1 false 0) = 744978 :=
  Exact.total_step fine3100_11 fine3100s11

private theorem fine3100s12 : slab 34 3 1 false 0 12 = 6065834 := by decide +kernel
private theorem fine3100_13 : Exact.total 13 (slab 34 3 1 false 0) = 6810812 :=
  Exact.total_step fine3100_12 fine3100s12

private theorem fine3100s13 : slab 34 3 1 false 0 13 = 50173264 := by decide +kernel
private theorem fine3100_14 : Exact.total 14 (slab 34 3 1 false 0) = 56984076 :=
  Exact.total_step fine3100_13 fine3100s13

private theorem fine3100s14 : slab 34 3 1 false 0 14 = 379805866 := by decide +kernel
private theorem fine3100_15 : Exact.total 15 (slab 34 3 1 false 0) = 436789942 :=
  Exact.total_step fine3100_14 fine3100s14

private theorem fine3100s15 : slab 34 3 1 false 0 15 = 2632864148 := by decide +kernel
private theorem fine3100_16 : Exact.total 16 (slab 34 3 1 false 0) = 3069654090 :=
  Exact.total_step fine3100_15 fine3100s15

private theorem fine3100s16 : slab 34 3 1 false 0 16 = 16725484412 := by decide +kernel
private theorem fine3100_17 : Exact.total 17 (slab 34 3 1 false 0) = 19795138502 :=
  Exact.total_step fine3100_16 fine3100s16

private theorem fine3100s17 : slab 34 3 1 false 0 17 = 97448993380 := by decide +kernel
private theorem fine3100_18 : Exact.total 18 (slab 34 3 1 false 0) = 117244131882 :=
  Exact.total_step fine3100_17 fine3100s17

private theorem fine3100s18 : slab 34 3 1 false 0 18 = 521273966084 := by decide +kernel
private theorem fine3100_19 : Exact.total 19 (slab 34 3 1 false 0) = 638518097966 :=
  Exact.total_step fine3100_18 fine3100s18

private theorem fine3100s19 : slab 34 3 1 false 0 19 = 2563221937192 := by decide +kernel
private theorem fine3100_20 : Exact.total 20 (slab 34 3 1 false 0) = 3201740035158 :=
  Exact.total_step fine3100_19 fine3100s19

private theorem fine3100s20 : slab 34 3 1 false 0 20 = 11604096280716 := by decide +kernel
private theorem fine3100_21 : Exact.total 21 (slab 34 3 1 false 0) = 14805836315874 :=
  Exact.total_step fine3100_20 fine3100s20

private theorem fine3100s21 : slab 34 3 1 false 0 21 = 48461016915104 := by decide +kernel
private theorem fine3100_22 : Exact.total 22 (slab 34 3 1 false 0) = 63266853230978 :=
  Exact.total_step fine3100_21 fine3100s21

private theorem fine3100s22 : slab 34 3 1 false 0 22 = 187165311968830 := by decide +kernel
private theorem fine3100_23 : Exact.total 23 (slab 34 3 1 false 0) = 250432165199808 :=
  Exact.total_step fine3100_22 fine3100s22

private theorem fine3100s23 : slab 34 3 1 false 0 23 = 670732797276448 := by decide +kernel
private theorem fine3100_24 : Exact.total 24 (slab 34 3 1 false 0) = 921164962476256 :=
  Exact.total_step fine3100_23 fine3100s23

private theorem fine3100s24 : slab 34 3 1 false 0 24 = 2240280623056060 := by decide +kernel
private theorem fine3100_25 : Exact.total 25 (slab 34 3 1 false 0) = 3161445585532316 :=
  Exact.total_step fine3100_24 fine3100s24

private theorem fine3100s25 : slab 34 3 1 false 0 25 = 7017184533457352 := by decide +kernel
private theorem fine3100_26 : Exact.total 26 (slab 34 3 1 false 0) = 10178630118989668 :=
  Exact.total_step fine3100_25 fine3100s25

private theorem fine3100s26 : slab 34 3 1 false 0 26 = 20794714824567574 := by decide +kernel
private theorem fine3100_27 : Exact.total 27 (slab 34 3 1 false 0) = 30973344943557242 :=
  Exact.total_step fine3100_26 fine3100s26

private theorem fine3100s27 : slab 34 3 1 false 0 27 = 59064464525795356 := by decide +kernel
private theorem fine3100_28 : Exact.total 28 (slab 34 3 1 false 0) = 90037809469352598 :=
  Exact.total_step fine3100_27 fine3100s27

private theorem fine3100s28 : slab 34 3 1 false 0 28 = 164060498004422034 := by decide +kernel
private theorem fine3100_29 : Exact.total 29 (slab 34 3 1 false 0) = 254098307473774632 :=
  Exact.total_step fine3100_28 fine3100s28

private theorem fine3100s29 : slab 34 3 1 false 0 29 = 460364234019154680 := by decide +kernel
private theorem fine3100_30 : Exact.total 30 (slab 34 3 1 false 0) = 714462541492929312 :=
  Exact.total_step fine3100_29 fine3100s29

private theorem fine3100s30 : slab 34 3 1 false 0 30 = 1378985804011214678 := by decide +kernel
private theorem fine3100_31 : Exact.total 31 (slab 34 3 1 false 0) = 2093448345504143990 :=
  Exact.total_step fine3100_30 fine3100s30

private theorem fine3100s31 : slab 34 3 1 false 0 31 = 4836448736204303596 := by decide +kernel
private theorem fine3100_32 : Exact.total 32 (slab 34 3 1 false 0) = 6929897081708447586 :=
  Exact.total_step fine3100_31 fine3100s31

private theorem fine3100s32 : slab 34 3 1 false 0 32 = 22079690066790636328 := by decide +kernel
private theorem fine3100_33 : Exact.total 33 (slab 34 3 1 false 0) = 29009587148499083914 :=
  Exact.total_step fine3100_32 fine3100s32

private theorem fine3100s33 : slab 34 3 1 false 0 33 = 113398397152196755352 := by decide +kernel
private theorem fine3100_34 : Exact.total 34 (slab 34 3 1 false 0) = 142407984300695839266 :=
  Exact.total_step fine3100_33 fine3100s33

private theorem fine3100s34 : slab 34 3 1 false 0 34 = 265015235262626816004 := by decide +kernel
private theorem fine3100_35 : Exact.total 35 (slab 34 3 1 false 0) = 407423219563322655270 :=
  Exact.total_step fine3100_34 fine3100s34

private theorem fine3100s35 : slab 34 3 1 false 0 35 = 113398397152196755352 := by decide +kernel
private theorem fine3100_36 : Exact.total 36 (slab 34 3 1 false 0) = 520821616715519410622 :=
  Exact.total_step fine3100_35 fine3100s35

private theorem fine3100s36 : slab 34 3 1 false 0 36 = 22079690066790636328 := by decide +kernel
private theorem fine3100_37 : Exact.total 37 (slab 34 3 1 false 0) = 542901306782310046950 :=
  Exact.total_step fine3100_36 fine3100s36

private theorem fine3100s37 : slab 34 3 1 false 0 37 = 4836448736204303596 := by decide +kernel
private theorem fine3100_38 : Exact.total 38 (slab 34 3 1 false 0) = 547737755518514350546 :=
  Exact.total_step fine3100_37 fine3100s37

private theorem fine3100s38 : slab 34 3 1 false 0 38 = 1378985804011214678 := by decide +kernel
private theorem fine3100_39 : Exact.total 39 (slab 34 3 1 false 0) = 549116741322525565224 :=
  Exact.total_step fine3100_38 fine3100s38

private theorem fine3100s39 : slab 34 3 1 false 0 39 = 460364234019154680 := by decide +kernel
private theorem fine3100_40 : Exact.total 40 (slab 34 3 1 false 0) = 549577105556544719904 :=
  Exact.total_step fine3100_39 fine3100s39

private theorem fine3100s40 : slab 34 3 1 false 0 40 = 164060498004422034 := by decide +kernel
private theorem fine3100_41 : Exact.total 41 (slab 34 3 1 false 0) = 549741166054549141938 :=
  Exact.total_step fine3100_40 fine3100s40

private theorem fine3100s41 : slab 34 3 1 false 0 41 = 59064464525795356 := by decide +kernel
private theorem fine3100_42 : Exact.total 42 (slab 34 3 1 false 0) = 549800230519074937294 :=
  Exact.total_step fine3100_41 fine3100s41

private theorem fine3100s42 : slab 34 3 1 false 0 42 = 20794714824567574 := by decide +kernel
private theorem fine3100_43 : Exact.total 43 (slab 34 3 1 false 0) = 549821025233899504868 :=
  Exact.total_step fine3100_42 fine3100s42

private theorem fine3100s43 : slab 34 3 1 false 0 43 = 7017184533457352 := by decide +kernel
private theorem fine3100_44 : Exact.total 44 (slab 34 3 1 false 0) = 549828042418432962220 :=
  Exact.total_step fine3100_43 fine3100s43

private theorem fine3100s44 : slab 34 3 1 false 0 44 = 2240280623056060 := by decide +kernel
private theorem fine3100_45 : Exact.total 45 (slab 34 3 1 false 0) = 549830282699056018280 :=
  Exact.total_step fine3100_44 fine3100s44

private theorem fine3100s45 : slab 34 3 1 false 0 45 = 670732797276448 := by decide +kernel
private theorem fine3100_46 : Exact.total 46 (slab 34 3 1 false 0) = 549830953431853294728 :=
  Exact.total_step fine3100_45 fine3100s45

private theorem fine3100s46 : slab 34 3 1 false 0 46 = 187165311968830 := by decide +kernel
private theorem fine3100_47 : Exact.total 47 (slab 34 3 1 false 0) = 549831140597165263558 :=
  Exact.total_step fine3100_46 fine3100s46

private theorem fine3100s47 : slab 34 3 1 false 0 47 = 48461016915104 := by decide +kernel
private theorem fine3100_48 : Exact.total 48 (slab 34 3 1 false 0) = 549831189058182178662 :=
  Exact.total_step fine3100_47 fine3100s47

private theorem fine3100s48 : slab 34 3 1 false 0 48 = 11604096280716 := by decide +kernel
private theorem fine3100_49 : Exact.total 49 (slab 34 3 1 false 0) = 549831200662278459378 :=
  Exact.total_step fine3100_48 fine3100s48

private theorem fine3100s49 : slab 34 3 1 false 0 49 = 2563221937192 := by decide +kernel
private theorem fine3100_50 : Exact.total 50 (slab 34 3 1 false 0) = 549831203225500396570 :=
  Exact.total_step fine3100_49 fine3100s49

private theorem fine3100s50 : slab 34 3 1 false 0 50 = 521273966084 := by decide +kernel
private theorem fine3100_51 : Exact.total 51 (slab 34 3 1 false 0) = 549831203746774362654 :=
  Exact.total_step fine3100_50 fine3100s50

private theorem fine3100s51 : slab 34 3 1 false 0 51 = 97448993380 := by decide +kernel
private theorem fine3100_52 : Exact.total 52 (slab 34 3 1 false 0) = 549831203844223356034 :=
  Exact.total_step fine3100_51 fine3100s51

private theorem fine3100s52 : slab 34 3 1 false 0 52 = 16725484412 := by decide +kernel
private theorem fine3100_53 : Exact.total 53 (slab 34 3 1 false 0) = 549831203860948840446 :=
  Exact.total_step fine3100_52 fine3100s52

private theorem fine3100s53 : slab 34 3 1 false 0 53 = 2632864148 := by decide +kernel
private theorem fine3100_54 : Exact.total 54 (slab 34 3 1 false 0) = 549831203863581704594 :=
  Exact.total_step fine3100_53 fine3100s53

private theorem fine3100s54 : slab 34 3 1 false 0 54 = 379805866 := by decide +kernel
private theorem fine3100_55 : Exact.total 55 (slab 34 3 1 false 0) = 549831203863961510460 :=
  Exact.total_step fine3100_54 fine3100s54

private theorem fine3100s55 : slab 34 3 1 false 0 55 = 50173264 := by decide +kernel
private theorem fine3100_56 : Exact.total 56 (slab 34 3 1 false 0) = 549831203864011683724 :=
  Exact.total_step fine3100_55 fine3100s55

private theorem fine3100s56 : slab 34 3 1 false 0 56 = 6065834 := by decide +kernel
private theorem fine3100_57 : Exact.total 57 (slab 34 3 1 false 0) = 549831203864017749558 :=
  Exact.total_step fine3100_56 fine3100s56

private theorem fine3100s57 : slab 34 3 1 false 0 57 = 670692 := by decide +kernel
private theorem fine3100_58 : Exact.total 58 (slab 34 3 1 false 0) = 549831203864018420250 :=
  Exact.total_step fine3100_57 fine3100s57

private theorem fine3100s58 : slab 34 3 1 false 0 58 = 67690 := by decide +kernel
private theorem fine3100_59 : Exact.total 59 (slab 34 3 1 false 0) = 549831203864018487940 :=
  Exact.total_step fine3100_58 fine3100s58

private theorem fine3100s59 : slab 34 3 1 false 0 59 = 6148 := by decide +kernel
private theorem fine3100_60 : Exact.total 60 (slab 34 3 1 false 0) = 549831203864018494088 :=
  Exact.total_step fine3100_59 fine3100s59

private theorem fine3100s60 : slab 34 3 1 false 0 60 = 448 := by decide +kernel
private theorem fine3100_61 : Exact.total 61 (slab 34 3 1 false 0) = 549831203864018494536 :=
  Exact.total_step fine3100_60 fine3100s60

private theorem fine3100s61 : slab 34 3 1 false 0 61 = 0 := by decide +kernel
private theorem fine3100_62 : Exact.total 62 (slab 34 3 1 false 0) = 549831203864018494536 :=
  Exact.total_step fine3100_61 fine3100s61

private theorem fine3100s62 : slab 34 3 1 false 0 62 = 0 := by decide +kernel
private theorem fine3100_63 : Exact.total 63 (slab 34 3 1 false 0) = 549831203864018494536 :=
  Exact.total_step fine3100_62 fine3100s62

private theorem fine3100s63 : slab 34 3 1 false 0 63 = 0 := by decide +kernel
private theorem fine3100_64 : Exact.total 64 (slab 34 3 1 false 0) = 549831203864018494536 :=
  Exact.total_step fine3100_63 fine3100s63

private theorem fine3100s64 : slab 34 3 1 false 0 64 = 0 := by decide +kernel
private theorem fine3100_65 : Exact.total 65 (slab 34 3 1 false 0) = 549831203864018494536 :=
  Exact.total_step fine3100_64 fine3100s64

private theorem fine3100s65 : slab 34 3 1 false 0 65 = 0 := by decide +kernel
private theorem fine3100_66 : Exact.total 66 (slab 34 3 1 false 0) = 549831203864018494536 :=
  Exact.total_step fine3100_65 fine3100s65

private theorem fine3100s66 : slab 34 3 1 false 0 66 = 0 := by decide +kernel
private theorem fine3100_67 : Exact.total 67 (slab 34 3 1 false 0) = 549831203864018494536 :=
  Exact.total_step fine3100_66 fine3100s66

private theorem fine3100s67 : slab 34 3 1 false 0 67 = 0 := by decide +kernel
private theorem fine3100_68 : Exact.total 68 (slab 34 3 1 false 0) = 549831203864018494536 :=
  Exact.total_step fine3100_67 fine3100s67

private theorem fine3100s68 : slab 34 3 1 false 0 68 = 0 := by decide +kernel
private theorem fine3100_69 : Exact.total 69 (slab 34 3 1 false 0) = 549831203864018494536 :=
  Exact.total_step fine3100_68 fine3100s68

theorem fine3100 : part 34 3 1 false 0 = 549831203864018494536 := fine3100_69

end LJ.Ewald.Code
