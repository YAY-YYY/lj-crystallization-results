import LJ.Step
import LJ.FineCode

namespace LJ.Ewald.Code
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fine6000_0 : Exact.total 0 (slab 34 6 0 false 0) = 0 := rfl

private theorem fine6000s0 : slab 34 6 0 false 0 0 = 748035 := by decide +kernel
private theorem fine6000_1 : Exact.total 1 (slab 34 6 0 false 0) = 748035 :=
  Exact.total_step fine6000_0 fine6000s0

private theorem fine6000s1 : slab 34 6 0 false 0 1 = 1017136 := by decide +kernel
private theorem fine6000_2 : Exact.total 2 (slab 34 6 0 false 0) = 1765171 :=
  Exact.total_step fine6000_1 fine6000s1

private theorem fine6000s2 : slab 34 6 0 false 0 2 = 1394089 := by decide +kernel
private theorem fine6000_3 : Exact.total 3 (slab 34 6 0 false 0) = 3159260 :=
  Exact.total_step fine6000_2 fine6000s2

private theorem fine6000s3 : slab 34 6 0 false 0 3 = 1927499 := by decide +kernel
private theorem fine6000_4 : Exact.total 4 (slab 34 6 0 false 0) = 5086759 :=
  Exact.total_step fine6000_3 fine6000s3

private theorem fine6000s4 : slab 34 6 0 false 0 4 = 2690224 := by decide +kernel
private theorem fine6000_5 : Exact.total 5 (slab 34 6 0 false 0) = 7776983 :=
  Exact.total_step fine6000_4 fine6000s4

private theorem fine6000s5 : slab 34 6 0 false 0 5 = 3793371 := by decide +kernel
private theorem fine6000_6 : Exact.total 6 (slab 34 6 0 false 0) = 11570354 :=
  Exact.total_step fine6000_5 fine6000s5

private theorem fine6000s6 : slab 34 6 0 false 0 6 = 5408435 := by decide +kernel
private theorem fine6000_7 : Exact.total 7 (slab 34 6 0 false 0) = 16978789 :=
  Exact.total_step fine6000_6 fine6000s6

private theorem fine6000s7 : slab 34 6 0 false 0 7 = 7804524 := by decide +kernel
private theorem fine6000_8 : Exact.total 8 (slab 34 6 0 false 0) = 24783313 :=
  Exact.total_step fine6000_7 fine6000s7

private theorem fine6000s8 : slab 34 6 0 false 0 8 = 11410584 := by decide +kernel
private theorem fine6000_9 : Exact.total 9 (slab 34 6 0 false 0) = 36193897 :=
  Exact.total_step fine6000_8 fine6000s8

private theorem fine6000s9 : slab 34 6 0 false 0 9 = 16922497 := by decide +kernel
private theorem fine6000_10 : Exact.total 10 (slab 34 6 0 false 0) = 53116394 :=
  Exact.total_step fine6000_9 fine6000s9

private theorem fine6000s10 : slab 34 6 0 false 0 10 = 25490407 := by decide +kernel
private theorem fine6000_11 : Exact.total 11 (slab 34 6 0 false 0) = 78606801 :=
  Exact.total_step fine6000_10 fine6000s10

private theorem fine6000s11 : slab 34 6 0 false 0 11 = 39054821 := by decide +kernel
private theorem fine6000_12 : Exact.total 12 (slab 34 6 0 false 0) = 117661622 :=
  Exact.total_step fine6000_11 fine6000s11

private theorem fine6000s12 : slab 34 6 0 false 0 12 = 60962225 := by decide +kernel
private theorem fine6000_13 : Exact.total 13 (slab 34 6 0 false 0) = 178623847 :=
  Exact.total_step fine6000_12 fine6000s12

private theorem fine6000s13 : slab 34 6 0 false 0 13 = 97124746 := by decide +kernel
private theorem fine6000_14 : Exact.total 14 (slab 34 6 0 false 0) = 275748593 :=
  Exact.total_step fine6000_13 fine6000s13

private theorem fine6000s14 : slab 34 6 0 false 0 14 = 158264443 := by decide +kernel
private theorem fine6000_15 : Exact.total 15 (slab 34 6 0 false 0) = 434013036 :=
  Exact.total_step fine6000_14 fine6000s14

private theorem fine6000s15 : slab 34 6 0 false 0 15 = 264394901 := by decide +kernel
private theorem fine6000_16 : Exact.total 16 (slab 34 6 0 false 0) = 698407937 :=
  Exact.total_step fine6000_15 fine6000s15

private theorem fine6000s16 : slab 34 6 0 false 0 16 = 454079096 := by decide +kernel
private theorem fine6000_17 : Exact.total 17 (slab 34 6 0 false 0) = 1152487033 :=
  Exact.total_step fine6000_16 fine6000s16

private theorem fine6000s17 : slab 34 6 0 false 0 17 = 804282705 := by decide +kernel
private theorem fine6000_18 : Exact.total 18 (slab 34 6 0 false 0) = 1956769738 :=
  Exact.total_step fine6000_17 fine6000s17

private theorem fine6000s18 : slab 34 6 0 false 0 18 = 1474763866 := by decide +kernel
private theorem fine6000_19 : Exact.total 19 (slab 34 6 0 false 0) = 3431533604 :=
  Exact.total_step fine6000_18 fine6000s18

private theorem fine6000s19 : slab 34 6 0 false 0 19 = 2812052638 := by decide +kernel
private theorem fine6000_20 : Exact.total 20 (slab 34 6 0 false 0) = 6243586242 :=
  Exact.total_step fine6000_19 fine6000s19

private theorem fine6000s20 : slab 34 6 0 false 0 20 = 5606128648 := by decide +kernel
private theorem fine6000_21 : Exact.total 21 (slab 34 6 0 false 0) = 11849714890 :=
  Exact.total_step fine6000_20 fine6000s20

private theorem fine6000s21 : slab 34 6 0 false 0 21 = 11762879640 := by decide +kernel
private theorem fine6000_22 : Exact.total 22 (slab 34 6 0 false 0) = 23612594530 :=
  Exact.total_step fine6000_21 fine6000s21

private theorem fine6000s22 : slab 34 6 0 false 0 22 = 26190061594 := by decide +kernel
private theorem fine6000_23 : Exact.total 23 (slab 34 6 0 false 0) = 49802656124 :=
  Exact.total_step fine6000_22 fine6000s22

private theorem fine6000s23 : slab 34 6 0 false 0 23 = 62520571517 := by decide +kernel
private theorem fine6000_24 : Exact.total 24 (slab 34 6 0 false 0) = 112323227641 :=
  Exact.total_step fine6000_23 fine6000s23

private theorem fine6000s24 : slab 34 6 0 false 0 24 = 162162387154 := by decide +kernel
private theorem fine6000_25 : Exact.total 25 (slab 34 6 0 false 0) = 274485614795 :=
  Exact.total_step fine6000_24 fine6000s24

private theorem fine6000s25 : slab 34 6 0 false 0 25 = 465077324274 := by decide +kernel
private theorem fine6000_26 : Exact.total 26 (slab 34 6 0 false 0) = 739562939069 :=
  Exact.total_step fine6000_25 fine6000s25

private theorem fine6000s26 : slab 34 6 0 false 0 26 = 1510255628574 := by decide +kernel
private theorem fine6000_27 : Exact.total 27 (slab 34 6 0 false 0) = 2249818567643 :=
  Exact.total_step fine6000_26 fine6000s26

private theorem fine6000s27 : slab 34 6 0 false 0 27 = 5740773581024 := by decide +kernel
private theorem fine6000_28 : Exact.total 28 (slab 34 6 0 false 0) = 7990592148667 :=
  Exact.total_step fine6000_27 fine6000s27

private theorem fine6000s28 : slab 34 6 0 false 0 28 = 26819178414189 := by decide +kernel
private theorem fine6000_29 : Exact.total 29 (slab 34 6 0 false 0) = 34809770562856 :=
  Exact.total_step fine6000_28 fine6000s28

private theorem fine6000s29 : slab 34 6 0 false 0 29 = 166094863811418 := by decide +kernel
private theorem fine6000_30 : Exact.total 30 (slab 34 6 0 false 0) = 200904634374274 :=
  Exact.total_step fine6000_29 fine6000s29

private theorem fine6000s30 : slab 34 6 0 false 0 30 = 1551100086638766 := by decide +kernel
private theorem fine6000_31 : Exact.total 31 (slab 34 6 0 false 0) = 1752004721013040 :=
  Exact.total_step fine6000_30 fine6000s30

private theorem fine6000s31 : slab 34 6 0 false 0 31 = 28276398339884280 := by decide +kernel
private theorem fine6000_32 : Exact.total 32 (slab 34 6 0 false 0) = 30028403060897320 :=
  Exact.total_step fine6000_31 fine6000s31

private theorem fine6000s32 : slab 34 6 0 false 0 32 = 1990036728010317396 := by decide +kernel
private theorem fine6000_33 : Exact.total 33 (slab 34 6 0 false 0) = 2020065131071214716 :=
  Exact.total_step fine6000_32 fine6000s32

private theorem fine6000s33 : slab 34 6 0 false 0 33 = 2004537456461580014324 := by decide +kernel
private theorem fine6000_34 : Exact.total 34 (slab 34 6 0 false 0) = 2006557521592651229040 :=
  Exact.total_step fine6000_33 fine6000s33

private theorem fine6000s34 : slab 34 6 0 false 0 34 = 2007762194798052861728 := by decide +kernel
private theorem fine6000_35 : Exact.total 35 (slab 34 6 0 false 0) = 4014319716390704090768 :=
  Exact.total_step fine6000_34 fine6000s34

private theorem fine6000s35 : slab 34 6 0 false 0 35 = 2004537456461580014324 := by decide +kernel
private theorem fine6000_36 : Exact.total 36 (slab 34 6 0 false 0) = 6018857172852284105092 :=
  Exact.total_step fine6000_35 fine6000s35

private theorem fine6000s36 : slab 34 6 0 false 0 36 = 1990036728010317396 := by decide +kernel
private theorem fine6000_37 : Exact.total 37 (slab 34 6 0 false 0) = 6020847209580294422488 :=
  Exact.total_step fine6000_36 fine6000s36

private theorem fine6000s37 : slab 34 6 0 false 0 37 = 28276398339884280 := by decide +kernel
private theorem fine6000_38 : Exact.total 38 (slab 34 6 0 false 0) = 6020875485978634306768 :=
  Exact.total_step fine6000_37 fine6000s37

private theorem fine6000s38 : slab 34 6 0 false 0 38 = 1551100086638766 := by decide +kernel
private theorem fine6000_39 : Exact.total 39 (slab 34 6 0 false 0) = 6020877037078720945534 :=
  Exact.total_step fine6000_38 fine6000s38

private theorem fine6000s39 : slab 34 6 0 false 0 39 = 166094863811418 := by decide +kernel
private theorem fine6000_40 : Exact.total 40 (slab 34 6 0 false 0) = 6020877203173584756952 :=
  Exact.total_step fine6000_39 fine6000s39

private theorem fine6000s40 : slab 34 6 0 false 0 40 = 26819178414189 := by decide +kernel
private theorem fine6000_41 : Exact.total 41 (slab 34 6 0 false 0) = 6020877229992763171141 :=
  Exact.total_step fine6000_40 fine6000s40

private theorem fine6000s41 : slab 34 6 0 false 0 41 = 5740773581024 := by decide +kernel
private theorem fine6000_42 : Exact.total 42 (slab 34 6 0 false 0) = 6020877235733536752165 :=
  Exact.total_step fine6000_41 fine6000s41

private theorem fine6000s42 : slab 34 6 0 false 0 42 = 1510255628574 := by decide +kernel
private theorem fine6000_43 : Exact.total 43 (slab 34 6 0 false 0) = 6020877237243792380739 :=
  Exact.total_step fine6000_42 fine6000s42

private theorem fine6000s43 : slab 34 6 0 false 0 43 = 465077324274 := by decide +kernel
private theorem fine6000_44 : Exact.total 44 (slab 34 6 0 false 0) = 6020877237708869705013 :=
  Exact.total_step fine6000_43 fine6000s43

private theorem fine6000s44 : slab 34 6 0 false 0 44 = 162162387154 := by decide +kernel
private theorem fine6000_45 : Exact.total 45 (slab 34 6 0 false 0) = 6020877237871032092167 :=
  Exact.total_step fine6000_44 fine6000s44

private theorem fine6000s45 : slab 34 6 0 false 0 45 = 62520571517 := by decide +kernel
private theorem fine6000_46 : Exact.total 46 (slab 34 6 0 false 0) = 6020877237933552663684 :=
  Exact.total_step fine6000_45 fine6000s45

private theorem fine6000s46 : slab 34 6 0 false 0 46 = 26190061594 := by decide +kernel
private theorem fine6000_47 : Exact.total 47 (slab 34 6 0 false 0) = 6020877237959742725278 :=
  Exact.total_step fine6000_46 fine6000s46

private theorem fine6000s47 : slab 34 6 0 false 0 47 = 11762879640 := by decide +kernel
private theorem fine6000_48 : Exact.total 48 (slab 34 6 0 false 0) = 6020877237971505604918 :=
  Exact.total_step fine6000_47 fine6000s47

private theorem fine6000s48 : slab 34 6 0 false 0 48 = 5606128648 := by decide +kernel
private theorem fine6000_49 : Exact.total 49 (slab 34 6 0 false 0) = 6020877237977111733566 :=
  Exact.total_step fine6000_48 fine6000s48

private theorem fine6000s49 : slab 34 6 0 false 0 49 = 2812052638 := by decide +kernel
private theorem fine6000_50 : Exact.total 50 (slab 34 6 0 false 0) = 6020877237979923786204 :=
  Exact.total_step fine6000_49 fine6000s49

private theorem fine6000s50 : slab 34 6 0 false 0 50 = 1474763866 := by decide +kernel
private theorem fine6000_51 : Exact.total 51 (slab 34 6 0 false 0) = 6020877237981398550070 :=
  Exact.total_step fine6000_50 fine6000s50

private theorem fine6000s51 : slab 34 6 0 false 0 51 = 804282705 := by decide +kernel
private theorem fine6000_52 : Exact.total 52 (slab 34 6 0 false 0) = 6020877237982202832775 :=
  Exact.total_step fine6000_51 fine6000s51

private theorem fine6000s52 : slab 34 6 0 false 0 52 = 454079096 := by decide +kernel
private theorem fine6000_53 : Exact.total 53 (slab 34 6 0 false 0) = 6020877237982656911871 :=
  Exact.total_step fine6000_52 fine6000s52

private theorem fine6000s53 : slab 34 6 0 false 0 53 = 264394901 := by decide +kernel
private theorem fine6000_54 : Exact.total 54 (slab 34 6 0 false 0) = 6020877237982921306772 :=
  Exact.total_step fine6000_53 fine6000s53

private theorem fine6000s54 : slab 34 6 0 false 0 54 = 158264443 := by decide +kernel
private theorem fine6000_55 : Exact.total 55 (slab 34 6 0 false 0) = 6020877237983079571215 :=
  Exact.total_step fine6000_54 fine6000s54

private theorem fine6000s55 : slab 34 6 0 false 0 55 = 97124746 := by decide +kernel
private theorem fine6000_56 : Exact.total 56 (slab 34 6 0 false 0) = 6020877237983176695961 :=
  Exact.total_step fine6000_55 fine6000s55

private theorem fine6000s56 : slab 34 6 0 false 0 56 = 60962225 := by decide +kernel
private theorem fine6000_57 : Exact.total 57 (slab 34 6 0 false 0) = 6020877237983237658186 :=
  Exact.total_step fine6000_56 fine6000s56

private theorem fine6000s57 : slab 34 6 0 false 0 57 = 39054821 := by decide +kernel
private theorem fine6000_58 : Exact.total 58 (slab 34 6 0 false 0) = 6020877237983276713007 :=
  Exact.total_step fine6000_57 fine6000s57

private theorem fine6000s58 : slab 34 6 0 false 0 58 = 25490407 := by decide +kernel
private theorem fine6000_59 : Exact.total 59 (slab 34 6 0 false 0) = 6020877237983302203414 :=
  Exact.total_step fine6000_58 fine6000s58

private theorem fine6000s59 : slab 34 6 0 false 0 59 = 16922497 := by decide +kernel
private theorem fine6000_60 : Exact.total 60 (slab 34 6 0 false 0) = 6020877237983319125911 :=
  Exact.total_step fine6000_59 fine6000s59

private theorem fine6000s60 : slab 34 6 0 false 0 60 = 11410584 := by decide +kernel
private theorem fine6000_61 : Exact.total 61 (slab 34 6 0 false 0) = 6020877237983330536495 :=
  Exact.total_step fine6000_60 fine6000s60

private theorem fine6000s61 : slab 34 6 0 false 0 61 = 7804524 := by decide +kernel
private theorem fine6000_62 : Exact.total 62 (slab 34 6 0 false 0) = 6020877237983338341019 :=
  Exact.total_step fine6000_61 fine6000s61

private theorem fine6000s62 : slab 34 6 0 false 0 62 = 5408435 := by decide +kernel
private theorem fine6000_63 : Exact.total 63 (slab 34 6 0 false 0) = 6020877237983343749454 :=
  Exact.total_step fine6000_62 fine6000s62

private theorem fine6000s63 : slab 34 6 0 false 0 63 = 3793371 := by decide +kernel
private theorem fine6000_64 : Exact.total 64 (slab 34 6 0 false 0) = 6020877237983347542825 :=
  Exact.total_step fine6000_63 fine6000s63

private theorem fine6000s64 : slab 34 6 0 false 0 64 = 2690224 := by decide +kernel
private theorem fine6000_65 : Exact.total 65 (slab 34 6 0 false 0) = 6020877237983350233049 :=
  Exact.total_step fine6000_64 fine6000s64

private theorem fine6000s65 : slab 34 6 0 false 0 65 = 1927499 := by decide +kernel
private theorem fine6000_66 : Exact.total 66 (slab 34 6 0 false 0) = 6020877237983352160548 :=
  Exact.total_step fine6000_65 fine6000s65

private theorem fine6000s66 : slab 34 6 0 false 0 66 = 1394089 := by decide +kernel
private theorem fine6000_67 : Exact.total 67 (slab 34 6 0 false 0) = 6020877237983353554637 :=
  Exact.total_step fine6000_66 fine6000s66

private theorem fine6000s67 : slab 34 6 0 false 0 67 = 1017136 := by decide +kernel
private theorem fine6000_68 : Exact.total 68 (slab 34 6 0 false 0) = 6020877237983354571773 :=
  Exact.total_step fine6000_67 fine6000s67

private theorem fine6000s68 : slab 34 6 0 false 0 68 = 748035 := by decide +kernel
private theorem fine6000_69 : Exact.total 69 (slab 34 6 0 false 0) = 6020877237983355319808 :=
  Exact.total_step fine6000_68 fine6000s68

theorem fine6000 : part 34 6 0 false 0 = 6020877237983355319808 := fine6000_69

end LJ.Ewald.Code
