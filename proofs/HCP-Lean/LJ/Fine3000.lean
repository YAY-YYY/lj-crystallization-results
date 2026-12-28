import LJ.Step
import LJ.FineCode

namespace LJ.Ewald.Code
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fine3000_0 : Exact.total 0 (slab 34 3 0 false 0) = 0 := rfl

private theorem fine3000s0 : slab 34 3 0 false 0 0 = 0 := by decide +kernel
private theorem fine3000_1 : Exact.total 1 (slab 34 3 0 false 0) = 0 :=
  Exact.total_step fine3000_0 fine3000s0

private theorem fine3000s1 : slab 34 3 0 false 0 1 = 0 := by decide +kernel
private theorem fine3000_2 : Exact.total 2 (slab 34 3 0 false 0) = 0 :=
  Exact.total_step fine3000_1 fine3000s1

private theorem fine3000s2 : slab 34 3 0 false 0 2 = 0 := by decide +kernel
private theorem fine3000_3 : Exact.total 3 (slab 34 3 0 false 0) = 0 :=
  Exact.total_step fine3000_2 fine3000s2

private theorem fine3000s3 : slab 34 3 0 false 0 3 = 0 := by decide +kernel
private theorem fine3000_4 : Exact.total 4 (slab 34 3 0 false 0) = 0 :=
  Exact.total_step fine3000_3 fine3000s3

private theorem fine3000s4 : slab 34 3 0 false 0 4 = 0 := by decide +kernel
private theorem fine3000_5 : Exact.total 5 (slab 34 3 0 false 0) = 0 :=
  Exact.total_step fine3000_4 fine3000s4

private theorem fine3000s5 : slab 34 3 0 false 0 5 = 0 := by decide +kernel
private theorem fine3000_6 : Exact.total 6 (slab 34 3 0 false 0) = 0 :=
  Exact.total_step fine3000_5 fine3000s5

private theorem fine3000s6 : slab 34 3 0 false 0 6 = 0 := by decide +kernel
private theorem fine3000_7 : Exact.total 7 (slab 34 3 0 false 0) = 0 :=
  Exact.total_step fine3000_6 fine3000s6

private theorem fine3000s7 : slab 34 3 0 false 0 7 = 114 := by decide +kernel
private theorem fine3000_8 : Exact.total 8 (slab 34 3 0 false 0) = 114 :=
  Exact.total_step fine3000_7 fine3000s7

private theorem fine3000s8 : slab 34 3 0 false 0 8 = 2025 := by decide +kernel
private theorem fine3000_9 : Exact.total 9 (slab 34 3 0 false 0) = 2139 :=
  Exact.total_step fine3000_8 fine3000s8

private theorem fine3000s9 : slab 34 3 0 false 0 9 = 24958 := by decide +kernel
private theorem fine3000_10 : Exact.total 10 (slab 34 3 0 false 0) = 27097 :=
  Exact.total_step fine3000_9 fine3000s9

private theorem fine3000s10 : slab 34 3 0 false 0 10 = 271144 := by decide +kernel
private theorem fine3000_11 : Exact.total 11 (slab 34 3 0 false 0) = 298241 :=
  Exact.total_step fine3000_10 fine3000s10

private theorem fine3000s11 : slab 34 3 0 false 0 11 = 2682568 := by decide +kernel
private theorem fine3000_12 : Exact.total 12 (slab 34 3 0 false 0) = 2980809 :=
  Exact.total_step fine3000_11 fine3000s11

private theorem fine3000s12 : slab 34 3 0 false 0 12 = 24257321 := by decide +kernel
private theorem fine3000_13 : Exact.total 13 (slab 34 3 0 false 0) = 27238130 :=
  Exact.total_step fine3000_12 fine3000s12

private theorem fine3000s13 : slab 34 3 0 false 0 13 = 200637274 := by decide +kernel
private theorem fine3000_14 : Exact.total 14 (slab 34 3 0 false 0) = 227875404 :=
  Exact.total_step fine3000_13 fine3000s13

private theorem fine3000s14 : slab 34 3 0 false 0 14 = 1518796600 := by decide +kernel
private theorem fine3000_15 : Exact.total 15 (slab 34 3 0 false 0) = 1746672004 :=
  Exact.total_step fine3000_14 fine3000s14

private theorem fine3000s15 : slab 34 3 0 false 0 15 = 10528492930 := by decide +kernel
private theorem fine3000_16 : Exact.total 16 (slab 34 3 0 false 0) = 12275164934 :=
  Exact.total_step fine3000_15 fine3000s15

private theorem fine3000s16 : slab 34 3 0 false 0 16 = 66883106072 := by decide +kernel
private theorem fine3000_17 : Exact.total 17 (slab 34 3 0 false 0) = 79158271006 :=
  Exact.total_step fine3000_16 fine3000s16

private theorem fine3000s17 : slab 34 3 0 false 0 17 = 389686248506 := by decide +kernel
private theorem fine3000_18 : Exact.total 18 (slab 34 3 0 false 0) = 468844519512 :=
  Exact.total_step fine3000_17 fine3000s17

private theorem fine3000s18 : slab 34 3 0 false 0 18 = 2084508918652 := by decide +kernel
private theorem fine3000_19 : Exact.total 19 (slab 34 3 0 false 0) = 2553353438164 :=
  Exact.total_step fine3000_18 fine3000s18

private theorem fine3000s19 : slab 34 3 0 false 0 19 = 10250001600412 := by decide +kernel
private theorem fine3000_20 : Exact.total 20 (slab 34 3 0 false 0) = 12803355038576 :=
  Exact.total_step fine3000_19 fine3000s19

private theorem fine3000s20 : slab 34 3 0 false 0 20 = 46403319085000 := by decide +kernel
private theorem fine3000_21 : Exact.total 21 (slab 34 3 0 false 0) = 59206674123576 :=
  Exact.total_step fine3000_20 fine3000s20

private theorem fine3000s21 : slab 34 3 0 false 0 21 = 193789501280342 := by decide +kernel
private theorem fine3000_22 : Exact.total 22 (slab 34 3 0 false 0) = 252996175403918 :=
  Exact.total_step fine3000_21 fine3000s21

private theorem fine3000s22 : slab 34 3 0 false 0 22 = 748450502534077 := by decide +kernel
private theorem fine3000_23 : Exact.total 23 (slab 34 3 0 false 0) = 1001446677937995 :=
  Exact.total_step fine3000_22 fine3000s22

private theorem fine3000s23 : slab 34 3 0 false 0 23 = 2682175954134620 := by decide +kernel
private theorem fine3000_24 : Exact.total 24 (slab 34 3 0 false 0) = 3683622632072615 :=
  Exact.total_step fine3000_23 fine3000s23

private theorem fine3000s24 : slab 34 3 0 false 0 24 = 8958599974359017 := by decide +kernel
private theorem fine3000_25 : Exact.total 25 (slab 34 3 0 false 0) = 12642222606431632 :=
  Exact.total_step fine3000_24 fine3000s24

private theorem fine3000s25 : slab 34 3 0 false 0 25 = 28060837042256942 := by decide +kernel
private theorem fine3000_26 : Exact.total 26 (slab 34 3 0 false 0) = 40703059648688574 :=
  Exact.total_step fine3000_25 fine3000s25

private theorem fine3000s26 : slab 34 3 0 false 0 26 = 83155449896899898 := by decide +kernel
private theorem fine3000_27 : Exact.total 27 (slab 34 3 0 false 0) = 123858509545588472 :=
  Exact.total_step fine3000_26 fine3000s26

private theorem fine3000s27 : slab 34 3 0 false 0 27 = 236191528550168804 := by decide +kernel
private theorem fine3000_28 : Exact.total 28 (slab 34 3 0 false 0) = 360050038095757276 :=
  Exact.total_step fine3000_27 fine3000s27

private theorem fine3000s28 : slab 34 3 0 false 0 28 = 656063496313530206 := by decide +kernel
private theorem fine3000_29 : Exact.total 29 (slab 34 3 0 false 0) = 1016113534409287482 :=
  Exact.total_step fine3000_28 fine3000s28

private theorem fine3000s29 : slab 34 3 0 false 0 29 = 1841168942277376290 := by decide +kernel
private theorem fine3000_30 : Exact.total 30 (slab 34 3 0 false 0) = 2857282476686663772 :=
  Exact.total_step fine3000_29 fine3000s29

private theorem fine3000s30 : slab 34 3 0 false 0 30 = 5523456901961122646 := by decide +kernel
private theorem fine3000_31 : Exact.total 31 (slab 34 3 0 false 0) = 8380739378647786418 :=
  Exact.total_step fine3000_30 fine3000s30

private theorem fine3000s31 : slab 34 3 0 false 0 31 = 19734725978154296426 := by decide +kernel
private theorem fine3000_32 : Exact.total 32 (slab 34 3 0 false 0) = 28115465356802082844 :=
  Exact.total_step fine3000_31 fine3000s31

private theorem fine3000s32 : slab 34 3 0 false 0 32 = 109210165957503337164 := by decide +kernel
private theorem fine3000_33 : Exact.total 33 (slab 34 3 0 false 0) = 137325631314305420008 :=
  Exact.total_step fine3000_32 fine3000s32

private theorem fine3000s33 : slab 34 3 0 false 0 33 = 2194899911773610768654 := by decide +kernel
private theorem fine3000_34 : Exact.total 34 (slab 34 3 0 false 0) = 2332225543087916188662 :=
  Exact.total_step fine3000_33 fine3000s33

private theorem fine3000s34 : slab 34 3 0 false 0 34 = 2244051644753802966578 := by decide +kernel
private theorem fine3000_35 : Exact.total 35 (slab 34 3 0 false 0) = 4576277187841719155240 :=
  Exact.total_step fine3000_34 fine3000s34

private theorem fine3000s35 : slab 34 3 0 false 0 35 = 2194899911773610768654 := by decide +kernel
private theorem fine3000_36 : Exact.total 36 (slab 34 3 0 false 0) = 6771177099615329923894 :=
  Exact.total_step fine3000_35 fine3000s35

private theorem fine3000s36 : slab 34 3 0 false 0 36 = 109210165957503337164 := by decide +kernel
private theorem fine3000_37 : Exact.total 37 (slab 34 3 0 false 0) = 6880387265572833261058 :=
  Exact.total_step fine3000_36 fine3000s36

private theorem fine3000s37 : slab 34 3 0 false 0 37 = 19734725978154296426 := by decide +kernel
private theorem fine3000_38 : Exact.total 38 (slab 34 3 0 false 0) = 6900121991550987557484 :=
  Exact.total_step fine3000_37 fine3000s37

private theorem fine3000s38 : slab 34 3 0 false 0 38 = 5523456901961122646 := by decide +kernel
private theorem fine3000_39 : Exact.total 39 (slab 34 3 0 false 0) = 6905645448452948680130 :=
  Exact.total_step fine3000_38 fine3000s38

private theorem fine3000s39 : slab 34 3 0 false 0 39 = 1841168942277376290 := by decide +kernel
private theorem fine3000_40 : Exact.total 40 (slab 34 3 0 false 0) = 6907486617395226056420 :=
  Exact.total_step fine3000_39 fine3000s39

private theorem fine3000s40 : slab 34 3 0 false 0 40 = 656063496313530206 := by decide +kernel
private theorem fine3000_41 : Exact.total 41 (slab 34 3 0 false 0) = 6908142680891539586626 :=
  Exact.total_step fine3000_40 fine3000s40

private theorem fine3000s41 : slab 34 3 0 false 0 41 = 236191528550168804 := by decide +kernel
private theorem fine3000_42 : Exact.total 42 (slab 34 3 0 false 0) = 6908378872420089755430 :=
  Exact.total_step fine3000_41 fine3000s41

private theorem fine3000s42 : slab 34 3 0 false 0 42 = 83155449896899898 := by decide +kernel
private theorem fine3000_43 : Exact.total 43 (slab 34 3 0 false 0) = 6908462027869986655328 :=
  Exact.total_step fine3000_42 fine3000s42

private theorem fine3000s43 : slab 34 3 0 false 0 43 = 28060837042256942 := by decide +kernel
private theorem fine3000_44 : Exact.total 44 (slab 34 3 0 false 0) = 6908490088707028912270 :=
  Exact.total_step fine3000_43 fine3000s43

private theorem fine3000s44 : slab 34 3 0 false 0 44 = 8958599974359017 := by decide +kernel
private theorem fine3000_45 : Exact.total 45 (slab 34 3 0 false 0) = 6908499047307003271287 :=
  Exact.total_step fine3000_44 fine3000s44

private theorem fine3000s45 : slab 34 3 0 false 0 45 = 2682175954134620 := by decide +kernel
private theorem fine3000_46 : Exact.total 46 (slab 34 3 0 false 0) = 6908501729482957405907 :=
  Exact.total_step fine3000_45 fine3000s45

private theorem fine3000s46 : slab 34 3 0 false 0 46 = 748450502534077 := by decide +kernel
private theorem fine3000_47 : Exact.total 47 (slab 34 3 0 false 0) = 6908502477933459939984 :=
  Exact.total_step fine3000_46 fine3000s46

private theorem fine3000s47 : slab 34 3 0 false 0 47 = 193789501280342 := by decide +kernel
private theorem fine3000_48 : Exact.total 48 (slab 34 3 0 false 0) = 6908502671722961220326 :=
  Exact.total_step fine3000_47 fine3000s47

private theorem fine3000s48 : slab 34 3 0 false 0 48 = 46403319085000 := by decide +kernel
private theorem fine3000_49 : Exact.total 49 (slab 34 3 0 false 0) = 6908502718126280305326 :=
  Exact.total_step fine3000_48 fine3000s48

private theorem fine3000s49 : slab 34 3 0 false 0 49 = 10250001600412 := by decide +kernel
private theorem fine3000_50 : Exact.total 50 (slab 34 3 0 false 0) = 6908502728376281905738 :=
  Exact.total_step fine3000_49 fine3000s49

private theorem fine3000s50 : slab 34 3 0 false 0 50 = 2084508918652 := by decide +kernel
private theorem fine3000_51 : Exact.total 51 (slab 34 3 0 false 0) = 6908502730460790824390 :=
  Exact.total_step fine3000_50 fine3000s50

private theorem fine3000s51 : slab 34 3 0 false 0 51 = 389686248506 := by decide +kernel
private theorem fine3000_52 : Exact.total 52 (slab 34 3 0 false 0) = 6908502730850477072896 :=
  Exact.total_step fine3000_51 fine3000s51

private theorem fine3000s52 : slab 34 3 0 false 0 52 = 66883106072 := by decide +kernel
private theorem fine3000_53 : Exact.total 53 (slab 34 3 0 false 0) = 6908502730917360178968 :=
  Exact.total_step fine3000_52 fine3000s52

private theorem fine3000s53 : slab 34 3 0 false 0 53 = 10528492930 := by decide +kernel
private theorem fine3000_54 : Exact.total 54 (slab 34 3 0 false 0) = 6908502730927888671898 :=
  Exact.total_step fine3000_53 fine3000s53

private theorem fine3000s54 : slab 34 3 0 false 0 54 = 1518796600 := by decide +kernel
private theorem fine3000_55 : Exact.total 55 (slab 34 3 0 false 0) = 6908502730929407468498 :=
  Exact.total_step fine3000_54 fine3000s54

private theorem fine3000s55 : slab 34 3 0 false 0 55 = 200637274 := by decide +kernel
private theorem fine3000_56 : Exact.total 56 (slab 34 3 0 false 0) = 6908502730929608105772 :=
  Exact.total_step fine3000_55 fine3000s55

private theorem fine3000s56 : slab 34 3 0 false 0 56 = 24257321 := by decide +kernel
private theorem fine3000_57 : Exact.total 57 (slab 34 3 0 false 0) = 6908502730929632363093 :=
  Exact.total_step fine3000_56 fine3000s56

private theorem fine3000s57 : slab 34 3 0 false 0 57 = 2682568 := by decide +kernel
private theorem fine3000_58 : Exact.total 58 (slab 34 3 0 false 0) = 6908502730929635045661 :=
  Exact.total_step fine3000_57 fine3000s57

private theorem fine3000s58 : slab 34 3 0 false 0 58 = 271144 := by decide +kernel
private theorem fine3000_59 : Exact.total 59 (slab 34 3 0 false 0) = 6908502730929635316805 :=
  Exact.total_step fine3000_58 fine3000s58

private theorem fine3000s59 : slab 34 3 0 false 0 59 = 24958 := by decide +kernel
private theorem fine3000_60 : Exact.total 60 (slab 34 3 0 false 0) = 6908502730929635341763 :=
  Exact.total_step fine3000_59 fine3000s59

private theorem fine3000s60 : slab 34 3 0 false 0 60 = 2025 := by decide +kernel
private theorem fine3000_61 : Exact.total 61 (slab 34 3 0 false 0) = 6908502730929635343788 :=
  Exact.total_step fine3000_60 fine3000s60

private theorem fine3000s61 : slab 34 3 0 false 0 61 = 114 := by decide +kernel
private theorem fine3000_62 : Exact.total 62 (slab 34 3 0 false 0) = 6908502730929635343902 :=
  Exact.total_step fine3000_61 fine3000s61

private theorem fine3000s62 : slab 34 3 0 false 0 62 = 0 := by decide +kernel
private theorem fine3000_63 : Exact.total 63 (slab 34 3 0 false 0) = 6908502730929635343902 :=
  Exact.total_step fine3000_62 fine3000s62

private theorem fine3000s63 : slab 34 3 0 false 0 63 = 0 := by decide +kernel
private theorem fine3000_64 : Exact.total 64 (slab 34 3 0 false 0) = 6908502730929635343902 :=
  Exact.total_step fine3000_63 fine3000s63

private theorem fine3000s64 : slab 34 3 0 false 0 64 = 0 := by decide +kernel
private theorem fine3000_65 : Exact.total 65 (slab 34 3 0 false 0) = 6908502730929635343902 :=
  Exact.total_step fine3000_64 fine3000s64

private theorem fine3000s65 : slab 34 3 0 false 0 65 = 0 := by decide +kernel
private theorem fine3000_66 : Exact.total 66 (slab 34 3 0 false 0) = 6908502730929635343902 :=
  Exact.total_step fine3000_65 fine3000s65

private theorem fine3000s66 : slab 34 3 0 false 0 66 = 0 := by decide +kernel
private theorem fine3000_67 : Exact.total 67 (slab 34 3 0 false 0) = 6908502730929635343902 :=
  Exact.total_step fine3000_66 fine3000s66

private theorem fine3000s67 : slab 34 3 0 false 0 67 = 0 := by decide +kernel
private theorem fine3000_68 : Exact.total 68 (slab 34 3 0 false 0) = 6908502730929635343902 :=
  Exact.total_step fine3000_67 fine3000s67

private theorem fine3000s68 : slab 34 3 0 false 0 68 = 0 := by decide +kernel
private theorem fine3000_69 : Exact.total 69 (slab 34 3 0 false 0) = 6908502730929635343902 :=
  Exact.total_step fine3000_68 fine3000s68

theorem fine3000 : part 34 3 0 false 0 = 6908502730929635343902 := fine3000_69

end LJ.Ewald.Code
