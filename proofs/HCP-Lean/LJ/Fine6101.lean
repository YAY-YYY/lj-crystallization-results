import LJ.Step
import LJ.FineCode

namespace LJ.Ewald.Code
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fine6101_0 : Exact.total 0 (slab 34 6 1 false 1) = 0 := rfl

private theorem fine6101s0 : slab 34 6 1 false 1 0 = 102110 := by decide +kernel
private theorem fine6101_1 : Exact.total 1 (slab 34 6 1 false 1) = 102110 :=
  Exact.total_step fine6101_0 fine6101s0

private theorem fine6101s1 : slab 34 6 1 false 1 1 = 139722 := by decide +kernel
private theorem fine6101_2 : Exact.total 2 (slab 34 6 1 false 1) = 241832 :=
  Exact.total_step fine6101_1 fine6101s1

private theorem fine6101s2 : slab 34 6 1 false 1 2 = 192542 := by decide +kernel
private theorem fine6101_3 : Exact.total 3 (slab 34 6 1 false 1) = 434374 :=
  Exact.total_step fine6101_2 fine6101s2

private theorem fine6101s3 : slab 34 6 1 false 1 3 = 267600 := by decide +kernel
private theorem fine6101_4 : Exact.total 4 (slab 34 6 1 false 1) = 701974 :=
  Exact.total_step fine6101_3 fine6101s3

private theorem fine6101s4 : slab 34 6 1 false 1 4 = 375360 := by decide +kernel
private theorem fine6101_5 : Exact.total 5 (slab 34 6 1 false 1) = 1077334 :=
  Exact.total_step fine6101_4 fine6101s4

private theorem fine6101s5 : slab 34 6 1 false 1 5 = 531742 := by decide +kernel
private theorem fine6101_6 : Exact.total 6 (slab 34 6 1 false 1) = 1609076 :=
  Exact.total_step fine6101_5 fine6101s5

private theorem fine6101s6 : slab 34 6 1 false 1 6 = 761732 := by decide +kernel
private theorem fine6101_7 : Exact.total 7 (slab 34 6 1 false 1) = 2370808 :=
  Exact.total_step fine6101_6 fine6101s6

private theorem fine6101s7 : slab 34 6 1 false 1 7 = 1104522 := by decide +kernel
private theorem fine6101_8 : Exact.total 8 (slab 34 6 1 false 1) = 3475330 :=
  Exact.total_step fine6101_7 fine6101s7

private theorem fine6101s8 : slab 34 6 1 false 1 8 = 1623018 := by decide +kernel
private theorem fine6101_9 : Exact.total 9 (slab 34 6 1 false 1) = 5098348 :=
  Exact.total_step fine6101_8 fine6101s8

private theorem fine6101s9 : slab 34 6 1 false 1 9 = 2419872 := by decide +kernel
private theorem fine6101_10 : Exact.total 10 (slab 34 6 1 false 1) = 7518220 :=
  Exact.total_step fine6101_9 fine6101s9

private theorem fine6101s10 : slab 34 6 1 false 1 10 = 3665836 := by decide +kernel
private theorem fine6101_11 : Exact.total 11 (slab 34 6 1 false 1) = 11184056 :=
  Exact.total_step fine6101_10 fine6101s10

private theorem fine6101s11 : slab 34 6 1 false 1 11 = 5651266 := by decide +kernel
private theorem fine6101_12 : Exact.total 12 (slab 34 6 1 false 1) = 16835322 :=
  Exact.total_step fine6101_11 fine6101s11

private theorem fine6101s12 : slab 34 6 1 false 1 12 = 8880362 := by decide +kernel
private theorem fine6101_13 : Exact.total 13 (slab 34 6 1 false 1) = 25715684 :=
  Exact.total_step fine6101_12 fine6101s12

private theorem fine6101s13 : slab 34 6 1 false 1 13 = 14251990 := by decide +kernel
private theorem fine6101_14 : Exact.total 14 (slab 34 6 1 false 1) = 39967674 :=
  Exact.total_step fine6101_13 fine6101s13

private theorem fine6101s14 : slab 34 6 1 false 1 14 = 23411384 := by decide +kernel
private theorem fine6101_15 : Exact.total 15 (slab 34 6 1 false 1) = 63379058 :=
  Exact.total_step fine6101_14 fine6101s14

private theorem fine6101s15 : slab 34 6 1 false 1 15 = 39460922 := by decide +kernel
private theorem fine6101_16 : Exact.total 16 (slab 34 6 1 false 1) = 102839980 :=
  Exact.total_step fine6101_15 fine6101s15

private theorem fine6101s16 : slab 34 6 1 false 1 16 = 68446560 := by decide +kernel
private theorem fine6101_17 : Exact.total 17 (slab 34 6 1 false 1) = 171286540 :=
  Exact.total_step fine6101_16 fine6101s16

private theorem fine6101s17 : slab 34 6 1 false 1 17 = 122588082 := by decide +kernel
private theorem fine6101_18 : Exact.total 18 (slab 34 6 1 false 1) = 293874622 :=
  Exact.total_step fine6101_17 fine6101s17

private theorem fine6101s18 : slab 34 6 1 false 1 18 = 227610264 := by decide +kernel
private theorem fine6101_19 : Exact.total 19 (slab 34 6 1 false 1) = 521484886 :=
  Exact.total_step fine6101_18 fine6101s18

private theorem fine6101s19 : slab 34 6 1 false 1 19 = 440205881 := by decide +kernel
private theorem fine6101_20 : Exact.total 20 (slab 34 6 1 false 1) = 961690767 :=
  Exact.total_step fine6101_19 fine6101s19

private theorem fine6101s20 : slab 34 6 1 false 1 20 = 891970748 := by decide +kernel
private theorem fine6101_21 : Exact.total 21 (slab 34 6 1 false 1) = 1853661515 :=
  Exact.total_step fine6101_20 fine6101s20

private theorem fine6101s21 : slab 34 6 1 false 1 21 = 1907025437 := by decide +kernel
private theorem fine6101_22 : Exact.total 22 (slab 34 6 1 false 1) = 3760686952 :=
  Exact.total_step fine6101_21 fine6101s21

private theorem fine6101s22 : slab 34 6 1 false 1 22 = 4340238284 := by decide +kernel
private theorem fine6101_23 : Exact.total 23 (slab 34 6 1 false 1) = 8100925236 :=
  Exact.total_step fine6101_22 fine6101s22

private theorem fine6101s23 : slab 34 6 1 false 1 23 = 10633957635 := by decide +kernel
private theorem fine6101_24 : Exact.total 24 (slab 34 6 1 false 1) = 18734882871 :=
  Exact.total_step fine6101_23 fine6101s23

private theorem fine6101s24 : slab 34 6 1 false 1 24 = 28458697510 := by decide +kernel
private theorem fine6101_25 : Exact.total 25 (slab 34 6 1 false 1) = 47193580381 :=
  Exact.total_step fine6101_24 fine6101s24

private theorem fine6101s25 : slab 34 6 1 false 1 25 = 84812864125 := by decide +kernel
private theorem fine6101_26 : Exact.total 26 (slab 34 6 1 false 1) = 132006444506 :=
  Exact.total_step fine6101_25 fine6101s25

private theorem fine6101s26 : slab 34 6 1 false 1 26 = 289013671646 := by decide +kernel
private theorem fine6101_27 : Exact.total 27 (slab 34 6 1 false 1) = 421020116152 :=
  Exact.total_step fine6101_26 fine6101s26

private theorem fine6101s27 : slab 34 6 1 false 1 27 = 1169275570127 := by decide +kernel
private theorem fine6101_28 : Exact.total 28 (slab 34 6 1 false 1) = 1590295686279 :=
  Exact.total_step fine6101_27 fine6101s27

private theorem fine6101s28 : slab 34 6 1 false 1 28 = 5942459275100 := by decide +kernel
private theorem fine6101_29 : Exact.total 29 (slab 34 6 1 false 1) = 7532754961379 :=
  Exact.total_step fine6101_28 fine6101s28

private theorem fine6101s29 : slab 34 6 1 false 1 29 = 41646559144535 := by decide +kernel
private theorem fine6101_30 : Exact.total 30 (slab 34 6 1 false 1) = 49179314105914 :=
  Exact.total_step fine6101_29 fine6101s29

private theorem fine6101s30 : slab 34 6 1 false 1 30 = 484747865227606 := by decide +kernel
private theorem fine6101_31 : Exact.total 31 (slab 34 6 1 false 1) = 533927179333520 :=
  Exact.total_step fine6101_30 fine6101s30

private theorem fine6101s31 : slab 34 6 1 false 1 31 = 14290094583517751 := by decide +kernel
private theorem fine6101_32 : Exact.total 32 (slab 34 6 1 false 1) = 14824021762851271 :=
  Exact.total_step fine6101_31 fine6101s31

private theorem fine6101s32 : slab 34 6 1 false 1 32 = 1898161518133953530 := by decide +kernel
private theorem fine6101_33 : Exact.total 33 (slab 34 6 1 false 1) = 1912985539896804801 :=
  Exact.total_step fine6101_32 fine6101s32

private theorem fine6101s33 : slab 34 6 1 false 1 33 = 2034030593118440421271 := by decide +kernel
private theorem fine6101_34 : Exact.total 34 (slab 34 6 1 false 1) = 2035943578658337226072 :=
  Exact.total_step fine6101_33 fine6101s33

private theorem fine6101s34 : slab 34 6 1 false 1 34 = 4007195710238500801136 := by decide +kernel
private theorem fine6101_35 : Exact.total 35 (slab 34 6 1 false 1) = 6043139288896838027208 :=
  Exact.total_step fine6101_34 fine6101s34

private theorem fine6101s35 : slab 34 6 1 false 1 35 = 17510168642116771871 := by decide +kernel
private theorem fine6101_36 : Exact.total 36 (slab 34 6 1 false 1) = 6060649457538954799079 :=
  Exact.total_step fine6101_35 fine6101s35

private theorem fine6101s36 : slab 34 6 1 false 1 36 = 60215939435558052 := by decide +kernel
private theorem fine6101_37 : Exact.total 37 (slab 34 6 1 false 1) = 6060709673478390357131 :=
  Exact.total_step fine6101_36 fine6101s36

private theorem fine6101s37 : slab 34 6 1 false 1 37 = 1309816900074607 := by decide +kernel
private theorem fine6101_38 : Exact.total 38 (slab 34 6 1 false 1) = 6060710983295290431738 :=
  Exact.total_step fine6101_37 fine6101s37

private theorem fine6101s38 : slab 34 6 1 false 1 38 = 87957343136684 := by decide +kernel
private theorem fine6101_39 : Exact.total 39 (slab 34 6 1 false 1) = 6060711071252633568422 :=
  Exact.total_step fine6101_38 fine6101s38

private theorem fine6101s39 : slab 34 6 1 false 1 39 = 10903660057069 := by decide +kernel
private theorem fine6101_40 : Exact.total 40 (slab 34 6 1 false 1) = 6060711082156293625491 :=
  Exact.total_step fine6101_39 fine6101s39

private theorem fine6101s40 : slab 34 6 1 false 1 40 = 1953032682360 := by decide +kernel
private theorem fine6101_41 : Exact.total 41 (slab 34 6 1 false 1) = 6060711084109326307851 :=
  Exact.total_step fine6101_40 fine6101s40

private theorem fine6101s41 : slab 34 6 1 false 1 41 = 450787854677 := by decide +kernel
private theorem fine6101_42 : Exact.total 42 (slab 34 6 1 false 1) = 6060711084560114162528 :=
  Exact.total_step fine6101_41 fine6101s41

private theorem fine6101s42 : slab 34 6 1 false 1 42 = 125543807532 := by decide +kernel
private theorem fine6101_43 : Exact.total 43 (slab 34 6 1 false 1) = 6060711084685657970060 :=
  Exact.total_step fine6101_42 fine6101s42

private theorem fine6101s43 : slab 34 6 1 false 1 43 = 40421714321 := by decide +kernel
private theorem fine6101_44 : Exact.total 44 (slab 34 6 1 false 1) = 6060711084726079684381 :=
  Exact.total_step fine6101_43 fine6101s43

private theorem fine6101s44 : slab 34 6 1 false 1 44 = 14607565562 := by decide +kernel
private theorem fine6101_45 : Exact.total 45 (slab 34 6 1 false 1) = 6060711084740687249943 :=
  Exact.total_step fine6101_44 fine6101s44

private theorem fine6101s45 : slab 34 6 1 false 1 45 = 5799693003 := by decide +kernel
private theorem fine6101_46 : Exact.total 46 (slab 34 6 1 false 1) = 6060711084746486942946 :=
  Exact.total_step fine6101_45 fine6101s45

private theorem fine6101s46 : slab 34 6 1 false 1 46 = 2489863522 := by decide +kernel
private theorem fine6101_47 : Exact.total 47 (slab 34 6 1 false 1) = 6060711084748976806468 :=
  Exact.total_step fine6101_46 fine6101s46

private theorem fine6101s47 : slab 34 6 1 false 1 47 = 1141799459 := by decide +kernel
private theorem fine6101_48 : Exact.total 48 (slab 34 6 1 false 1) = 6060711084750118605927 :=
  Exact.total_step fine6101_47 fine6101s47

private theorem fine6101s48 : slab 34 6 1 false 1 48 = 553986366 := by decide +kernel
private theorem fine6101_49 : Exact.total 49 (slab 34 6 1 false 1) = 6060711084750672592293 :=
  Exact.total_step fine6101_48 fine6101s48

private theorem fine6101s49 : slab 34 6 1 false 1 49 = 282223807 := by decide +kernel
private theorem fine6101_50 : Exact.total 50 (slab 34 6 1 false 1) = 6060711084750954816100 :=
  Exact.total_step fine6101_49 fine6101s49

private theorem fine6101s50 : slab 34 6 1 false 1 50 = 150033984 := by decide +kernel
private theorem fine6101_51 : Exact.total 51 (slab 34 6 1 false 1) = 6060711084751104850084 :=
  Exact.total_step fine6101_50 fine6101s50

private theorem fine6101s51 : slab 34 6 1 false 1 51 = 82809394 := by decide +kernel
private theorem fine6101_52 : Exact.total 52 (slab 34 6 1 false 1) = 6060711084751187659478 :=
  Exact.total_step fine6101_51 fine6101s51

private theorem fine6101s52 : slab 34 6 1 false 1 52 = 47252452 := by decide +kernel
private theorem fine6101_53 : Exact.total 53 (slab 34 6 1 false 1) = 6060711084751234911930 :=
  Exact.total_step fine6101_52 fine6101s52

private theorem fine6101s53 : slab 34 6 1 false 1 53 = 27776014 := by decide +kernel
private theorem fine6101_54 : Exact.total 54 (slab 34 6 1 false 1) = 6060711084751262687944 :=
  Exact.total_step fine6101_53 fine6101s53

private theorem fine6101s54 : slab 34 6 1 false 1 54 = 16768556 := by decide +kernel
private theorem fine6101_55 : Exact.total 55 (slab 34 6 1 false 1) = 6060711084751279456500 :=
  Exact.total_step fine6101_54 fine6101s54

private theorem fine6101s55 : slab 34 6 1 false 1 55 = 10369614 := by decide +kernel
private theorem fine6101_56 : Exact.total 56 (slab 34 6 1 false 1) = 6060711084751289826114 :=
  Exact.total_step fine6101_55 fine6101s55

private theorem fine6101s56 : slab 34 6 1 false 1 56 = 6553546 := by decide +kernel
private theorem fine6101_57 : Exact.total 57 (slab 34 6 1 false 1) = 6060711084751296379660 :=
  Exact.total_step fine6101_56 fine6101s56

private theorem fine6101s57 : slab 34 6 1 false 1 57 = 4224410 := by decide +kernel
private theorem fine6101_58 : Exact.total 58 (slab 34 6 1 false 1) = 6060711084751300604070 :=
  Exact.total_step fine6101_57 fine6101s57

private theorem fine6101s58 : slab 34 6 1 false 1 58 = 2772346 := by decide +kernel
private theorem fine6101_59 : Exact.total 59 (slab 34 6 1 false 1) = 6060711084751303376416 :=
  Exact.total_step fine6101_58 fine6101s58

private theorem fine6101s59 : slab 34 6 1 false 1 59 = 1849464 := by decide +kernel
private theorem fine6101_60 : Exact.total 60 (slab 34 6 1 false 1) = 6060711084751305225880 :=
  Exact.total_step fine6101_59 fine6101s59

private theorem fine6101s60 : slab 34 6 1 false 1 60 = 1252386 := by decide +kernel
private theorem fine6101_61 : Exact.total 61 (slab 34 6 1 false 1) = 6060711084751306478266 :=
  Exact.total_step fine6101_60 fine6101s60

private theorem fine6101s61 : slab 34 6 1 false 1 61 = 859772 := by decide +kernel
private theorem fine6101_62 : Exact.total 62 (slab 34 6 1 false 1) = 6060711084751307338038 :=
  Exact.total_step fine6101_61 fine6101s61

private theorem fine6101s62 : slab 34 6 1 false 1 62 = 597562 := by decide +kernel
private theorem fine6101_63 : Exact.total 63 (slab 34 6 1 false 1) = 6060711084751307935600 :=
  Exact.total_step fine6101_62 fine6101s62

private theorem fine6101s63 : slab 34 6 1 false 1 63 = 420078 := by decide +kernel
private theorem fine6101_64 : Exact.total 64 (slab 34 6 1 false 1) = 6060711084751308355678 :=
  Exact.total_step fine6101_63 fine6101s63

private theorem fine6101s64 : slab 34 6 1 false 1 64 = 298340 := by decide +kernel
private theorem fine6101_65 : Exact.total 65 (slab 34 6 1 false 1) = 6060711084751308654018 :=
  Exact.total_step fine6101_64 fine6101s64

private theorem fine6101s65 : slab 34 6 1 false 1 65 = 213956 := by decide +kernel
private theorem fine6101_66 : Exact.total 66 (slab 34 6 1 false 1) = 6060711084751308867974 :=
  Exact.total_step fine6101_65 fine6101s65

private theorem fine6101s66 : slab 34 6 1 false 1 66 = 154692 := by decide +kernel
private theorem fine6101_67 : Exact.total 67 (slab 34 6 1 false 1) = 6060711084751309022666 :=
  Exact.total_step fine6101_66 fine6101s66

private theorem fine6101s67 : slab 34 6 1 false 1 67 = 112706 := by decide +kernel
private theorem fine6101_68 : Exact.total 68 (slab 34 6 1 false 1) = 6060711084751309135372 :=
  Exact.total_step fine6101_67 fine6101s67

private theorem fine6101s68 : slab 34 6 1 false 1 68 = 82676 := by decide +kernel
private theorem fine6101_69 : Exact.total 69 (slab 34 6 1 false 1) = 6060711084751309218048 :=
  Exact.total_step fine6101_68 fine6101s68

theorem fine6101 : part 34 6 1 false 1 = 6060711084751309218048 := fine6101_69

end LJ.Ewald.Code
