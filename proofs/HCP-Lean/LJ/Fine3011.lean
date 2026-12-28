import LJ.Step
import LJ.FineCode

namespace LJ.Ewald.Code
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fine3011_0 : Exact.total 0 (slab 34 3 0 true 1) = 0 := rfl

private theorem fine3011s0 : slab 34 3 0 true 1 0 = 0 := by decide +kernel
private theorem fine3011_1 : Exact.total 1 (slab 34 3 0 true 1) = 0 :=
  Exact.total_step fine3011_0 fine3011s0

private theorem fine3011s1 : slab 34 3 0 true 1 1 = 0 := by decide +kernel
private theorem fine3011_2 : Exact.total 2 (slab 34 3 0 true 1) = 0 :=
  Exact.total_step fine3011_1 fine3011s1

private theorem fine3011s2 : slab 34 3 0 true 1 2 = 0 := by decide +kernel
private theorem fine3011_3 : Exact.total 3 (slab 34 3 0 true 1) = 0 :=
  Exact.total_step fine3011_2 fine3011s2

private theorem fine3011s3 : slab 34 3 0 true 1 3 = 0 := by decide +kernel
private theorem fine3011_4 : Exact.total 4 (slab 34 3 0 true 1) = 0 :=
  Exact.total_step fine3011_3 fine3011s3

private theorem fine3011s4 : slab 34 3 0 true 1 4 = 0 := by decide +kernel
private theorem fine3011_5 : Exact.total 5 (slab 34 3 0 true 1) = 0 :=
  Exact.total_step fine3011_4 fine3011s4

private theorem fine3011s5 : slab 34 3 0 true 1 5 = 0 := by decide +kernel
private theorem fine3011_6 : Exact.total 6 (slab 34 3 0 true 1) = 0 :=
  Exact.total_step fine3011_5 fine3011s5

private theorem fine3011s6 : slab 34 3 0 true 1 6 = 0 := by decide +kernel
private theorem fine3011_7 : Exact.total 7 (slab 34 3 0 true 1) = 0 :=
  Exact.total_step fine3011_6 fine3011s6

private theorem fine3011s7 : slab 34 3 0 true 1 7 = 318 := by decide +kernel
private theorem fine3011_8 : Exact.total 8 (slab 34 3 0 true 1) = 318 :=
  Exact.total_step fine3011_7 fine3011s7

private theorem fine3011s8 : slab 34 3 0 true 1 8 = 4788 := by decide +kernel
private theorem fine3011_9 : Exact.total 9 (slab 34 3 0 true 1) = 5106 :=
  Exact.total_step fine3011_8 fine3011s8

private theorem fine3011s9 : slab 34 3 0 true 1 9 = 55888 := by decide +kernel
private theorem fine3011_10 : Exact.total 10 (slab 34 3 0 true 1) = 60994 :=
  Exact.total_step fine3011_9 fine3011s9

private theorem fine3011s10 : slab 34 3 0 true 1 10 = 587956 := by decide +kernel
private theorem fine3011_11 : Exact.total 11 (slab 34 3 0 true 1) = 648950 :=
  Exact.total_step fine3011_10 fine3011s10

private theorem fine3011s11 : slab 34 3 0 true 1 11 = 5644642 := by decide +kernel
private theorem fine3011_12 : Exact.total 12 (slab 34 3 0 true 1) = 6293592 :=
  Exact.total_step fine3011_11 fine3011s11

private theorem fine3011s12 : slab 34 3 0 true 1 12 = 49543784 := by decide +kernel
private theorem fine3011_13 : Exact.total 13 (slab 34 3 0 true 1) = 55837376 :=
  Exact.total_step fine3011_12 fine3011s12

private theorem fine3011s13 : slab 34 3 0 true 1 13 = 397836476 := by decide +kernel
private theorem fine3011_14 : Exact.total 14 (slab 34 3 0 true 1) = 453673852 :=
  Exact.total_step fine3011_13 fine3011s13

private theorem fine3011s14 : slab 34 3 0 true 1 14 = 2924295900 := by decide +kernel
private theorem fine3011_15 : Exact.total 15 (slab 34 3 0 true 1) = 3377969752 :=
  Exact.total_step fine3011_14 fine3011s14

private theorem fine3011s15 : slab 34 3 0 true 1 15 = 19688497434 := by decide +kernel
private theorem fine3011_16 : Exact.total 16 (slab 34 3 0 true 1) = 23066467186 :=
  Exact.total_step fine3011_15 fine3011s15

private theorem fine3011s16 : slab 34 3 0 true 1 16 = 121507105828 := by decide +kernel
private theorem fine3011_17 : Exact.total 17 (slab 34 3 0 true 1) = 144573573014 :=
  Exact.total_step fine3011_16 fine3011s16

private theorem fine3011s17 : slab 34 3 0 true 1 17 = 687981690826 := by decide +kernel
private theorem fine3011_18 : Exact.total 18 (slab 34 3 0 true 1) = 832555263840 :=
  Exact.total_step fine3011_17 fine3011s17

private theorem fine3011s18 : slab 34 3 0 true 1 18 = 3577751273508 := by decide +kernel
private theorem fine3011_19 : Exact.total 19 (slab 34 3 0 true 1) = 4410306537348 :=
  Exact.total_step fine3011_18 fine3011s18

private theorem fine3011s19 : slab 34 3 0 true 1 19 = 17111291935066 := by decide +kernel
private theorem fine3011_20 : Exact.total 20 (slab 34 3 0 true 1) = 21521598472414 :=
  Exact.total_step fine3011_19 fine3011s19

private theorem fine3011s20 : slab 34 3 0 true 1 20 = 75391362557660 := by decide +kernel
private theorem fine3011_21 : Exact.total 21 (slab 34 3 0 true 1) = 96912961030074 :=
  Exact.total_step fine3011_20 fine3011s20

private theorem fine3011s21 : slab 34 3 0 true 1 21 = 306655251142956 := by decide +kernel
private theorem fine3011_22 : Exact.total 22 (slab 34 3 0 true 1) = 403568212173030 :=
  Exact.total_step fine3011_21 fine3011s21

private theorem fine3011s22 : slab 34 3 0 true 1 22 = 1154692405178700 := by decide +kernel
private theorem fine3011_23 : Exact.total 23 (slab 34 3 0 true 1) = 1558260617351730 :=
  Exact.total_step fine3011_22 fine3011s22

private theorem fine3011s23 : slab 34 3 0 true 1 23 = 4039748551200620 := by decide +kernel
private theorem fine3011_24 : Exact.total 24 (slab 34 3 0 true 1) = 5598009168552350 :=
  Exact.total_step fine3011_23 fine3011s23

private theorem fine3011s24 : slab 34 3 0 true 1 24 = 13196717811734232 := by decide +kernel
private theorem fine3011_25 : Exact.total 25 (slab 34 3 0 true 1) = 18794726980286582 :=
  Exact.total_step fine3011_24 fine3011s24

private theorem fine3011s25 : slab 34 3 0 true 1 25 = 40532720481157236 := by decide +kernel
private theorem fine3011_26 : Exact.total 26 (slab 34 3 0 true 1) = 59327447461443818 :=
  Exact.total_step fine3011_25 fine3011s25

private theorem fine3011s26 : slab 34 3 0 true 1 26 = 118225198395176144 := by decide +kernel
private theorem fine3011_27 : Exact.total 27 (slab 34 3 0 true 1) = 177552645856619962 :=
  Exact.total_step fine3011_26 fine3011s26

private theorem fine3011s27 : slab 34 3 0 true 1 27 = 332414091824135498 := by decide +kernel
private theorem fine3011_28 : Exact.total 28 (slab 34 3 0 true 1) = 509966737680755460 :=
  Exact.total_step fine3011_27 fine3011s27

private theorem fine3011s28 : slab 34 3 0 true 1 28 = 922365542565871000 := by decide +kernel
private theorem fine3011_29 : Exact.total 29 (slab 34 3 0 true 1) = 1432332280246626460 :=
  Exact.total_step fine3011_28 fine3011s28

private theorem fine3011s29 : slab 34 3 0 true 1 29 = 2625585318055880476 := by decide +kernel
private theorem fine3011_30 : Exact.total 30 (slab 34 3 0 true 1) = 4057917598302506936 :=
  Exact.total_step fine3011_29 fine3011s29

private theorem fine3011s30 : slab 34 3 0 true 1 30 = 8210739294266239200 := by decide +kernel
private theorem fine3011_31 : Exact.total 31 (slab 34 3 0 true 1) = 12268656892568746136 :=
  Exact.total_step fine3011_30 fine3011s30

private theorem fine3011s31 : slab 34 3 0 true 1 31 = 32124352496837226736 := by decide +kernel
private theorem fine3011_32 : Exact.total 32 (slab 34 3 0 true 1) = 44393009389405972872 :=
  Exact.total_step fine3011_31 fine3011s31

private theorem fine3011s32 : slab 34 3 0 true 1 32 = 200398706104752168964 := by decide +kernel
private theorem fine3011_33 : Exact.total 33 (slab 34 3 0 true 1) = 244791715494158141836 :=
  Exact.total_step fine3011_32 fine3011s32

private theorem fine3011s33 : slab 34 3 0 true 1 33 = 2562502229190299412580 := by decide +kernel
private theorem fine3011_34 : Exact.total 34 (slab 34 3 0 true 1) = 2807293944684457554416 :=
  Exact.total_step fine3011_33 fine3011s33

private theorem fine3011s34 : slab 34 3 0 true 1 34 = 4191158002125157302152 := by decide +kernel
private theorem fine3011_35 : Exact.total 35 (slab 34 3 0 true 1) = 6998451946809614856568 :=
  Exact.total_step fine3011_34 fine3011s34

private theorem fine3011s35 : slab 34 3 0 true 1 35 = 437450385329397576830 := by decide +kernel
private theorem fine3011_36 : Exact.total 36 (slab 34 3 0 true 1) = 7435902332139012433398 :=
  Exact.total_step fine3011_35 fine3011s35

private theorem fine3011s36 : slab 34 3 0 true 1 36 = 55278186659097608144 := by decide +kernel
private theorem fine3011_37 : Exact.total 37 (slab 34 3 0 true 1) = 7491180518798110041542 :=
  Exact.total_step fine3011_36 fine3011s36

private theorem fine3011s37 : slab 34 3 0 true 1 37 = 12504128514330853904 := by decide +kernel
private theorem fine3011_38 : Exact.total 38 (slab 34 3 0 true 1) = 7503684647312440895446 :=
  Exact.total_step fine3011_37 fine3011s37

private theorem fine3011s38 : slab 34 3 0 true 1 38 = 3781802525452611888 := by decide +kernel
private theorem fine3011_39 : Exact.total 39 (slab 34 3 0 true 1) = 7507466449837893507334 :=
  Exact.total_step fine3011_38 fine3011s38

private theorem fine3011s39 : slab 34 3 0 true 1 39 = 1300155448909332946 := by decide +kernel
private theorem fine3011_40 : Exact.total 40 (slab 34 3 0 true 1) = 7508766605286802840280 :=
  Exact.total_step fine3011_39 fine3011s39

private theorem fine3011s40 : slab 34 3 0 true 1 40 = 467094166269004500 := by decide +kernel
private theorem fine3011_41 : Exact.total 41 (slab 34 3 0 true 1) = 7509233699453071844780 :=
  Exact.total_step fine3011_40 fine3011s40

private theorem fine3011s41 : slab 34 3 0 true 1 41 = 167390138661479374 := by decide +kernel
private theorem fine3011_42 : Exact.total 42 (slab 34 3 0 true 1) = 7509401089591733324154 :=
  Exact.total_step fine3011_41 fine3011s41

private theorem fine3011s42 : slab 34 3 0 true 1 42 = 58210444259066548 := by decide +kernel
private theorem fine3011_43 : Exact.total 43 (slab 34 3 0 true 1) = 7509459300035992390702 :=
  Exact.total_step fine3011_42 fine3011s42

private theorem fine3011s43 : slab 34 3 0 true 1 43 = 19306629696943264 := by decide +kernel
private theorem fine3011_44 : Exact.total 44 (slab 34 3 0 true 1) = 7509478606665689333966 :=
  Exact.total_step fine3011_43 fine3011s43

private theorem fine3011s44 : slab 34 3 0 true 1 44 = 6038180357433052 := by decide +kernel
private theorem fine3011_45 : Exact.total 45 (slab 34 3 0 true 1) = 7509484644846046767018 :=
  Exact.total_step fine3011_44 fine3011s44

private theorem fine3011s45 : slab 34 3 0 true 1 45 = 1766922251200658 := by decide +kernel
private theorem fine3011_46 : Exact.total 46 (slab 34 3 0 true 1) = 7509486411768297967676 :=
  Exact.total_step fine3011_45 fine3011s45

private theorem fine3011s46 : slab 34 3 0 true 1 46 = 481109333009412 := by decide +kernel
private theorem fine3011_47 : Exact.total 47 (slab 34 3 0 true 1) = 7509486892877630977088 :=
  Exact.total_step fine3011_46 fine3011s46

private theorem fine3011s47 : slab 34 3 0 true 1 47 = 121404634696482 := by decide +kernel
private theorem fine3011_48 : Exact.total 48 (slab 34 3 0 true 1) = 7509487014282265673570 :=
  Exact.total_step fine3011_47 fine3011s47

private theorem fine3011s48 : slab 34 3 0 true 1 48 = 28306146670764 := by decide +kernel
private theorem fine3011_49 : Exact.total 49 (slab 34 3 0 true 1) = 7509487042588412344334 :=
  Exact.total_step fine3011_48 fine3011s48

private theorem fine3011s49 : slab 34 3 0 true 1 49 = 6083804981128 := by decide +kernel
private theorem fine3011_50 : Exact.total 50 (slab 34 3 0 true 1) = 7509487048672217325462 :=
  Exact.total_step fine3011_49 fine3011s49

private theorem fine3011s50 : slab 34 3 0 true 1 50 = 1203187001268 := by decide +kernel
private theorem fine3011_51 : Exact.total 51 (slab 34 3 0 true 1) = 7509487049875404326730 :=
  Exact.total_step fine3011_50 fine3011s50

private theorem fine3011s51 : slab 34 3 0 true 1 51 = 218639757954 := by decide +kernel
private theorem fine3011_52 : Exact.total 52 (slab 34 3 0 true 1) = 7509487050094044084684 :=
  Exact.total_step fine3011_51 fine3011s51

private theorem fine3011s52 : slab 34 3 0 true 1 52 = 36463484428 := by decide +kernel
private theorem fine3011_53 : Exact.total 53 (slab 34 3 0 true 1) = 7509487050130507569112 :=
  Exact.total_step fine3011_52 fine3011s52

private theorem fine3011s53 : slab 34 3 0 true 1 53 = 5575790254 := by decide +kernel
private theorem fine3011_54 : Exact.total 54 (slab 34 3 0 true 1) = 7509487050136083359366 :=
  Exact.total_step fine3011_53 fine3011s53

private theorem fine3011s54 : slab 34 3 0 true 1 54 = 781143324 := by decide +kernel
private theorem fine3011_55 : Exact.total 55 (slab 34 3 0 true 1) = 7509487050136864502690 :=
  Exact.total_step fine3011_54 fine3011s54

private theorem fine3011s55 : slab 34 3 0 true 1 55 = 100194246 := by decide +kernel
private theorem fine3011_56 : Exact.total 56 (slab 34 3 0 true 1) = 7509487050136964696936 :=
  Exact.total_step fine3011_55 fine3011s55

private theorem fine3011s56 : slab 34 3 0 true 1 56 = 11759628 := by decide +kernel
private theorem fine3011_57 : Exact.total 57 (slab 34 3 0 true 1) = 7509487050136976456564 :=
  Exact.total_step fine3011_56 fine3011s56

private theorem fine3011s57 : slab 34 3 0 true 1 57 = 1262226 := by decide +kernel
private theorem fine3011_58 : Exact.total 58 (slab 34 3 0 true 1) = 7509487050136977718790 :=
  Exact.total_step fine3011_57 fine3011s57

private theorem fine3011s58 : slab 34 3 0 true 1 58 = 123756 := by decide +kernel
private theorem fine3011_59 : Exact.total 59 (slab 34 3 0 true 1) = 7509487050136977842546 :=
  Exact.total_step fine3011_58 fine3011s58

private theorem fine3011s59 : slab 34 3 0 true 1 59 = 11018 := by decide +kernel
private theorem fine3011_60 : Exact.total 60 (slab 34 3 0 true 1) = 7509487050136977853564 :=
  Exact.total_step fine3011_59 fine3011s59

private theorem fine3011s60 : slab 34 3 0 true 1 60 = 824 := by decide +kernel
private theorem fine3011_61 : Exact.total 61 (slab 34 3 0 true 1) = 7509487050136977854388 :=
  Exact.total_step fine3011_60 fine3011s60

private theorem fine3011s61 : slab 34 3 0 true 1 61 = 30 := by decide +kernel
private theorem fine3011_62 : Exact.total 62 (slab 34 3 0 true 1) = 7509487050136977854418 :=
  Exact.total_step fine3011_61 fine3011s61

private theorem fine3011s62 : slab 34 3 0 true 1 62 = 0 := by decide +kernel
private theorem fine3011_63 : Exact.total 63 (slab 34 3 0 true 1) = 7509487050136977854418 :=
  Exact.total_step fine3011_62 fine3011s62

private theorem fine3011s63 : slab 34 3 0 true 1 63 = 0 := by decide +kernel
private theorem fine3011_64 : Exact.total 64 (slab 34 3 0 true 1) = 7509487050136977854418 :=
  Exact.total_step fine3011_63 fine3011s63

private theorem fine3011s64 : slab 34 3 0 true 1 64 = 0 := by decide +kernel
private theorem fine3011_65 : Exact.total 65 (slab 34 3 0 true 1) = 7509487050136977854418 :=
  Exact.total_step fine3011_64 fine3011s64

private theorem fine3011s65 : slab 34 3 0 true 1 65 = 0 := by decide +kernel
private theorem fine3011_66 : Exact.total 66 (slab 34 3 0 true 1) = 7509487050136977854418 :=
  Exact.total_step fine3011_65 fine3011s65

private theorem fine3011s66 : slab 34 3 0 true 1 66 = 0 := by decide +kernel
private theorem fine3011_67 : Exact.total 67 (slab 34 3 0 true 1) = 7509487050136977854418 :=
  Exact.total_step fine3011_66 fine3011s66

private theorem fine3011s67 : slab 34 3 0 true 1 67 = 0 := by decide +kernel
private theorem fine3011_68 : Exact.total 68 (slab 34 3 0 true 1) = 7509487050136977854418 :=
  Exact.total_step fine3011_67 fine3011s67

private theorem fine3011s68 : slab 34 3 0 true 1 68 = 0 := by decide +kernel
private theorem fine3011_69 : Exact.total 69 (slab 34 3 0 true 1) = 7509487050136977854418 :=
  Exact.total_step fine3011_68 fine3011s68

theorem fine3011 : part 34 3 0 true 1 = 7509487050136977854418 := fine3011_69

end LJ.Ewald.Code
