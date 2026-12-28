import LJ.Step
import LJ.FineCode

namespace LJ.Ewald.Code
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fine6001_0 : Exact.total 0 (slab 34 6 0 false 1) = 0 := rfl

private theorem fine6001s0 : slab 34 6 0 false 1 0 = 830146 := by decide +kernel
private theorem fine6001_1 : Exact.total 1 (slab 34 6 0 false 1) = 830146 :=
  Exact.total_step fine6001_0 fine6001s0

private theorem fine6001s1 : slab 34 6 0 false 1 1 = 1131238 := by decide +kernel
private theorem fine6001_2 : Exact.total 2 (slab 34 6 0 false 1) = 1961384 :=
  Exact.total_step fine6001_1 fine6001s1

private theorem fine6001s2 : slab 34 6 0 false 1 2 = 1554360 := by decide +kernel
private theorem fine6001_3 : Exact.total 3 (slab 34 6 0 false 1) = 3515744 :=
  Exact.total_step fine6001_2 fine6001s2

private theorem fine6001s3 : slab 34 6 0 false 1 3 = 2154926 := by decide +kernel
private theorem fine6001_4 : Exact.total 4 (slab 34 6 0 false 1) = 5670670 :=
  Exact.total_step fine6001_3 fine6001s3

private theorem fine6001s4 : slab 34 6 0 false 1 4 = 3016964 := by decide +kernel
private theorem fine6001_5 : Exact.total 5 (slab 34 6 0 false 1) = 8687634 :=
  Exact.total_step fine6001_4 fine6001s4

private theorem fine6001s5 : slab 34 6 0 false 1 5 = 4268294 := by decide +kernel
private theorem fine6001_6 : Exact.total 6 (slab 34 6 0 false 1) = 12955928 :=
  Exact.total_step fine6001_5 fine6001s5

private theorem fine6001s6 : slab 34 6 0 false 1 6 = 6108058 := by decide +kernel
private theorem fine6001_7 : Exact.total 7 (slab 34 6 0 false 1) = 19063986 :=
  Exact.total_step fine6001_6 fine6001s6

private theorem fine6001s7 : slab 34 6 0 false 1 7 = 8849952 := by decide +kernel
private theorem fine6001_8 : Exact.total 8 (slab 34 6 0 false 1) = 27913938 :=
  Exact.total_step fine6001_7 fine6001s7

private theorem fine6001s8 : slab 34 6 0 false 1 8 = 12996938 := by decide +kernel
private theorem fine6001_9 : Exact.total 9 (slab 34 6 0 false 1) = 40910876 :=
  Exact.total_step fine6001_8 fine6001s8

private theorem fine6001s9 : slab 34 6 0 false 1 9 = 19370108 := by decide +kernel
private theorem fine6001_10 : Exact.total 10 (slab 34 6 0 false 1) = 60280984 :=
  Exact.total_step fine6001_9 fine6001s9

private theorem fine6001s10 : slab 34 6 0 false 1 10 = 29335398 := by decide +kernel
private theorem fine6001_11 : Exact.total 11 (slab 34 6 0 false 1) = 89616382 :=
  Exact.total_step fine6001_10 fine6001s10

private theorem fine6001s11 : slab 34 6 0 false 1 11 = 45213838 := by decide +kernel
private theorem fine6001_12 : Exact.total 12 (slab 34 6 0 false 1) = 134830220 :=
  Exact.total_step fine6001_11 fine6001s11

private theorem fine6001s12 : slab 34 6 0 false 1 12 = 71039872 := by decide +kernel
private theorem fine6001_13 : Exact.total 13 (slab 34 6 0 false 1) = 205870092 :=
  Exact.total_step fine6001_12 fine6001s12

private theorem fine6001s13 : slab 34 6 0 false 1 13 = 114001450 := by decide +kernel
private theorem fine6001_14 : Exact.total 14 (slab 34 6 0 false 1) = 319871542 :=
  Exact.total_step fine6001_13 fine6001s13

private theorem fine6001s14 : slab 34 6 0 false 1 14 = 187256062 := by decide +kernel
private theorem fine6001_15 : Exact.total 15 (slab 34 6 0 false 1) = 507127604 :=
  Exact.total_step fine6001_14 fine6001s14

private theorem fine6001s15 : slab 34 6 0 false 1 15 = 315616280 := by decide +kernel
private theorem fine6001_16 : Exact.total 16 (slab 34 6 0 false 1) = 822743884 :=
  Exact.total_step fine6001_15 fine6001s15

private theorem fine6001s16 : slab 34 6 0 false 1 16 = 547436164 := by decide +kernel
private theorem fine6001_17 : Exact.total 17 (slab 34 6 0 false 1) = 1370180048 :=
  Exact.total_step fine6001_16 fine6001s16

private theorem fine6001s17 : slab 34 6 0 false 1 17 = 980446524 := by decide +kernel
private theorem fine6001_18 : Exact.total 18 (slab 34 6 0 false 1) = 2350626572 :=
  Exact.total_step fine6001_17 fine6001s17

private theorem fine6001s18 : slab 34 6 0 false 1 18 = 1820387364 := by decide +kernel
private theorem fine6001_19 : Exact.total 19 (slab 34 6 0 false 1) = 4171013936 :=
  Exact.total_step fine6001_18 fine6001s18

private theorem fine6001s19 : slab 34 6 0 false 1 19 = 3520674264 := by decide +kernel
private theorem fine6001_20 : Exact.total 20 (slab 34 6 0 false 1) = 7691688200 :=
  Exact.total_step fine6001_19 fine6001s19

private theorem fine6001s20 : slab 34 6 0 false 1 20 = 7133775516 := by decide +kernel
private theorem fine6001_21 : Exact.total 21 (slab 34 6 0 false 1) = 14825463716 :=
  Exact.total_step fine6001_20 fine6001s20

private theorem fine6001s21 : slab 34 6 0 false 1 21 = 15251927400 := by decide +kernel
private theorem fine6001_22 : Exact.total 22 (slab 34 6 0 false 1) = 30077391116 :=
  Exact.total_step fine6001_21 fine6001s21

private theorem fine6001s22 : slab 34 6 0 false 1 22 = 34712150468 := by decide +kernel
private theorem fine6001_23 : Exact.total 23 (slab 34 6 0 false 1) = 64789541584 :=
  Exact.total_step fine6001_22 fine6001s22

private theorem fine6001s23 : slab 34 6 0 false 1 23 = 85047731928 := by decide +kernel
private theorem fine6001_24 : Exact.total 24 (slab 34 6 0 false 1) = 149837273512 :=
  Exact.total_step fine6001_23 fine6001s23

private theorem fine6001s24 : slab 34 6 0 false 1 24 = 227605507154 := by decide +kernel
private theorem fine6001_25 : Exact.total 25 (slab 34 6 0 false 1) = 377442780666 :=
  Exact.total_step fine6001_24 fine6001s24

private theorem fine6001s25 : slab 34 6 0 false 1 25 = 678311756830 := by decide +kernel
private theorem fine6001_26 : Exact.total 26 (slab 34 6 0 false 1) = 1055754537496 :=
  Exact.total_step fine6001_25 fine6001s25

private theorem fine6001s26 : slab 34 6 0 false 1 26 = 2311449544750 := by decide +kernel
private theorem fine6001_27 : Exact.total 27 (slab 34 6 0 false 1) = 3367204082246 :=
  Exact.total_step fine6001_26 fine6001s26

private theorem fine6001s27 : slab 34 6 0 false 1 27 = 9351077375476 := by decide +kernel
private theorem fine6001_28 : Exact.total 28 (slab 34 6 0 false 1) = 12718281457722 :=
  Exact.total_step fine6001_27 fine6001s27

private theorem fine6001s28 : slab 34 6 0 false 1 28 = 47495783174562 := by decide +kernel
private theorem fine6001_29 : Exact.total 29 (slab 34 6 0 false 1) = 60214064632284 :=
  Exact.total_step fine6001_28 fine6001s28

private theorem fine6001s29 : slab 34 6 0 false 1 29 = 330852752627344 := by decide +kernel
private theorem fine6001_30 : Exact.total 30 (slab 34 6 0 false 1) = 391066817259628 :=
  Exact.total_step fine6001_29 fine6001s29

private theorem fine6001s30 : slab 34 6 0 false 1 30 = 3667441904871176 := by decide +kernel
private theorem fine6001_31 : Exact.total 31 (slab 34 6 0 false 1) = 4058508722130804 :=
  Exact.total_step fine6001_30 fine6001s30

private theorem fine6001s31 : slab 34 6 0 false 1 31 = 83798299681033556 := by decide +kernel
private theorem fine6001_32 : Exact.total 32 (slab 34 6 0 false 1) = 87856808403164360 :=
  Exact.total_step fine6001_31 fine6001s31

private theorem fine6001s32 : slab 34 6 0 false 1 32 = 5768930333732714464 := by decide +kernel
private theorem fine6001_33 : Exact.total 33 (slab 34 6 0 false 1) = 5856787142135878824 :=
  Exact.total_step fine6001_32 fine6001s32

private theorem fine6001s33 : slab 34 6 0 false 1 33 = 2065109588475653102168 := by decide +kernel
private theorem fine6001_34 : Exact.total 34 (slab 34 6 0 false 1) = 2070966375617788980992 :=
  Exact.total_step fine6001_33 fine6001s33

private theorem fine6001s34 : slab 34 6 0 false 1 34 = 4010106405482748074090 := by decide +kernel
private theorem fine6001_35 : Exact.total 35 (slab 34 6 0 false 1) = 6081072781100537055082 :=
  Exact.total_step fine6001_34 fine6001s34

private theorem fine6001s35 : slab 34 6 0 false 1 35 = 36871929586329194042 := by decide +kernel
private theorem fine6001_36 : Exact.total 36 (slab 34 6 0 false 1) = 6117944710686866249124 :=
  Exact.total_step fine6001_35 fine6001s35

private theorem fine6001s36 : slab 34 6 0 false 1 36 = 297273656344619346 := by decide +kernel
private theorem fine6001_37 : Exact.total 37 (slab 34 6 0 false 1) = 6118241984343210868470 :=
  Exact.total_step fine6001_36 fine6001s36

private theorem fine6001s37 : slab 34 6 0 false 1 37 = 9439836280086490 := by decide +kernel
private theorem fine6001_38 : Exact.total 38 (slab 34 6 0 false 1) = 6118251424179490954960 :=
  Exact.total_step fine6001_37 fine6001s37

private theorem fine6001s38 : slab 34 6 0 false 1 38 = 693678628823554 := by decide +kernel
private theorem fine6001_39 : Exact.total 39 (slab 34 6 0 false 1) = 6118252117858119778514 :=
  Exact.total_step fine6001_38 fine6001s38

private theorem fine6001s39 : slab 34 6 0 false 1 39 = 87079989182770 := by decide +kernel
private theorem fine6001_40 : Exact.total 40 (slab 34 6 0 false 1) = 6118252204938108961284 :=
  Exact.total_step fine6001_39 fine6001s39

private theorem fine6001s40 : slab 34 6 0 false 1 40 = 15617939592562 := by decide +kernel
private theorem fine6001_41 : Exact.total 41 (slab 34 6 0 false 1) = 6118252220556048553846 :=
  Exact.total_step fine6001_40 fine6001s40

private theorem fine6001s41 : slab 34 6 0 false 1 41 = 3605253870134 := by decide +kernel
private theorem fine6001_42 : Exact.total 42 (slab 34 6 0 false 1) = 6118252224161302423980 :=
  Exact.total_step fine6001_41 fine6001s41

private theorem fine6001s42 : slab 34 6 0 false 1 42 = 1004067103820 := by decide +kernel
private theorem fine6001_43 : Exact.total 43 (slab 34 6 0 false 1) = 6118252225165369527800 :=
  Exact.total_step fine6001_42 fine6001s42

private theorem fine6001s43 : slab 34 6 0 false 1 43 = 323282691268 := by decide +kernel
private theorem fine6001_44 : Exact.total 44 (slab 34 6 0 false 1) = 6118252225488652219068 :=
  Exact.total_step fine6001_43 fine6001s43

private theorem fine6001s44 : slab 34 6 0 false 1 44 = 116827647440 := by decide +kernel
private theorem fine6001_45 : Exact.total 45 (slab 34 6 0 false 1) = 6118252225605479866508 :=
  Exact.total_step fine6001_44 fine6001s44

private theorem fine6001s45 : slab 34 6 0 false 1 45 = 46384501906 := by decide +kernel
private theorem fine6001_46 : Exact.total 46 (slab 34 6 0 false 1) = 6118252225651864368414 :=
  Exact.total_step fine6001_45 fine6001s45

private theorem fine6001s46 : slab 34 6 0 false 1 46 = 19913319038 := by decide +kernel
private theorem fine6001_47 : Exact.total 47 (slab 34 6 0 false 1) = 6118252225671777687452 :=
  Exact.total_step fine6001_46 fine6001s46

private theorem fine6001s47 : slab 34 6 0 false 1 47 = 9131842760 := by decide +kernel
private theorem fine6001_48 : Exact.total 48 (slab 34 6 0 false 1) = 6118252225680909530212 :=
  Exact.total_step fine6001_47 fine6001s47

private theorem fine6001s48 : slab 34 6 0 false 1 48 = 4430661430 := by decide +kernel
private theorem fine6001_49 : Exact.total 49 (slab 34 6 0 false 1) = 6118252225685340191642 :=
  Exact.total_step fine6001_48 fine6001s48

private theorem fine6001s49 : slab 34 6 0 false 1 49 = 2257172486 := by decide +kernel
private theorem fine6001_50 : Exact.total 50 (slab 34 6 0 false 1) = 6118252225687597364128 :=
  Exact.total_step fine6001_49 fine6001s49

private theorem fine6001s50 : slab 34 6 0 false 1 50 = 1199952030 := by decide +kernel
private theorem fine6001_51 : Exact.total 51 (slab 34 6 0 false 1) = 6118252225688797316158 :=
  Exact.total_step fine6001_50 fine6001s50

private theorem fine6001s51 : slab 34 6 0 false 1 51 = 662306702 := by decide +kernel
private theorem fine6001_52 : Exact.total 52 (slab 34 6 0 false 1) = 6118252225689459622860 :=
  Exact.total_step fine6001_51 fine6001s51

private theorem fine6001s52 : slab 34 6 0 false 1 52 = 377930626 := by decide +kernel
private theorem fine6001_53 : Exact.total 53 (slab 34 6 0 false 1) = 6118252225689837553486 :=
  Exact.total_step fine6001_52 fine6001s52

private theorem fine6001s53 : slab 34 6 0 false 1 53 = 222163658 := by decide +kernel
private theorem fine6001_54 : Exact.total 54 (slab 34 6 0 false 1) = 6118252225690059717144 :=
  Exact.total_step fine6001_53 fine6001s53

private theorem fine6001s54 : slab 34 6 0 false 1 54 = 134128550 := by decide +kernel
private theorem fine6001_55 : Exact.total 55 (slab 34 6 0 false 1) = 6118252225690193845694 :=
  Exact.total_step fine6001_54 fine6001s54

private theorem fine6001s55 : slab 34 6 0 false 1 55 = 82950824 := by decide +kernel
private theorem fine6001_56 : Exact.total 56 (slab 34 6 0 false 1) = 6118252225690276796518 :=
  Exact.total_step fine6001_55 fine6001s55

private theorem fine6001s56 : slab 34 6 0 false 1 56 = 52430536 := by decide +kernel
private theorem fine6001_57 : Exact.total 57 (slab 34 6 0 false 1) = 6118252225690329227054 :=
  Exact.total_step fine6001_56 fine6001s56

private theorem fine6001s57 : slab 34 6 0 false 1 57 = 33802326 := by decide +kernel
private theorem fine6001_58 : Exact.total 58 (slab 34 6 0 false 1) = 6118252225690363029380 :=
  Exact.total_step fine6001_57 fine6001s57

private theorem fine6001s58 : slab 34 6 0 false 1 58 = 22189378 := by decide +kernel
private theorem fine6001_59 : Exact.total 59 (slab 34 6 0 false 1) = 6118252225690385218758 :=
  Exact.total_step fine6001_58 fine6001s58

private theorem fine6001s59 : slab 34 6 0 false 1 59 = 14808100 := by decide +kernel
private theorem fine6001_60 : Exact.total 60 (slab 34 6 0 false 1) = 6118252225690400026858 :=
  Exact.total_step fine6001_59 fine6001s59

private theorem fine6001s60 : slab 34 6 0 false 1 60 = 10032324 := by decide +kernel
private theorem fine6001_61 : Exact.total 61 (slab 34 6 0 false 1) = 6118252225690410059182 :=
  Exact.total_step fine6001_60 fine6001s60

private theorem fine6001s61 : slab 34 6 0 false 1 61 = 6891440 := by decide +kernel
private theorem fine6001_62 : Exact.total 62 (slab 34 6 0 false 1) = 6118252225690416950622 :=
  Exact.total_step fine6001_61 fine6001s61

private theorem fine6001s62 : slab 34 6 0 false 1 62 = 4794420 := by decide +kernel
private theorem fine6001_63 : Exact.total 63 (slab 34 6 0 false 1) = 6118252225690421745042 :=
  Exact.total_step fine6001_62 fine6001s62

private theorem fine6001s63 : slab 34 6 0 false 1 63 = 3374692 := by decide +kernel
private theorem fine6001_64 : Exact.total 64 (slab 34 6 0 false 1) = 6118252225690425119734 :=
  Exact.total_step fine6001_63 fine6001s63

private theorem fine6001s64 : slab 34 6 0 false 1 64 = 2400956 := by decide +kernel
private theorem fine6001_65 : Exact.total 65 (slab 34 6 0 false 1) = 6118252225690427520690 :=
  Exact.total_step fine6001_64 fine6001s64

private theorem fine6001s65 : slab 34 6 0 false 1 65 = 1725306 := by decide +kernel
private theorem fine6001_66 : Exact.total 66 (slab 34 6 0 false 1) = 6118252225690429245996 :=
  Exact.total_step fine6001_65 fine6001s65

private theorem fine6001s66 : slab 34 6 0 false 1 66 = 1251088 := by decide +kernel
private theorem fine6001_67 : Exact.total 67 (slab 34 6 0 false 1) = 6118252225690430497084 :=
  Exact.total_step fine6001_66 fine6001s66

private theorem fine6001s67 : slab 34 6 0 false 1 67 = 914980 := by decide +kernel
private theorem fine6001_68 : Exact.total 68 (slab 34 6 0 false 1) = 6118252225690431412064 :=
  Exact.total_step fine6001_67 fine6001s67

private theorem fine6001s68 : slab 34 6 0 false 1 68 = 674414 := by decide +kernel
private theorem fine6001_69 : Exact.total 69 (slab 34 6 0 false 1) = 6118252225690432086478 :=
  Exact.total_step fine6001_68 fine6001s68

theorem fine6001 : part 34 6 0 false 1 = 6118252225690432086478 := fine6001_69

end LJ.Ewald.Code
