import LJ.Step

/-! One coset of the sharp trial point. -/
namespace LJ.Exact
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem trial30_0 : total 0 (slab 80 2000 1333 3 0 0) = 0 := rfl

private theorem trial30slab0 : slab 80 2000 1333 3 0 0 0 = 3422667 := by decide +kernel
private theorem trial30_1 : total 1 (slab 80 2000 1333 3 0 0) = 3422667 :=
  total_step trial30_0 trial30slab0

private theorem trial30slab1 : slab 80 2000 1333 3 0 0 1 = 3625966 := by decide +kernel
private theorem trial30_2 : total 2 (slab 80 2000 1333 3 0 0) = 7048633 :=
  total_step trial30_1 trial30slab1

private theorem trial30slab2 : slab 80 2000 1333 3 0 0 2 = 3843404 := by decide +kernel
private theorem trial30_3 : total 3 (slab 80 2000 1333 3 0 0) = 10892037 :=
  total_step trial30_2 trial30slab2

private theorem trial30slab3 : slab 80 2000 1333 3 0 0 3 = 4076219 := by decide +kernel
private theorem trial30_4 : total 4 (slab 80 2000 1333 3 0 0) = 14968256 :=
  total_step trial30_3 trial30slab3

private theorem trial30slab4 : slab 80 2000 1333 3 0 0 4 = 4325105 := by decide +kernel
private theorem trial30_5 : total 5 (slab 80 2000 1333 3 0 0) = 19293361 :=
  total_step trial30_4 trial30slab4

private theorem trial30slab5 : slab 80 2000 1333 3 0 0 5 = 4592260 := by decide +kernel
private theorem trial30_6 : total 6 (slab 80 2000 1333 3 0 0) = 23885621 :=
  total_step trial30_5 trial30slab5

private theorem trial30slab6 : slab 80 2000 1333 3 0 0 6 = 4878442 := by decide +kernel
private theorem trial30_7 : total 7 (slab 80 2000 1333 3 0 0) = 28764063 :=
  total_step trial30_6 trial30slab6

private theorem trial30slab7 : slab 80 2000 1333 3 0 0 7 = 5185670 := by decide +kernel
private theorem trial30_8 : total 8 (slab 80 2000 1333 3 0 0) = 33949733 :=
  total_step trial30_7 trial30slab7

private theorem trial30slab8 : slab 80 2000 1333 3 0 0 8 = 5515495 := by decide +kernel
private theorem trial30_9 : total 9 (slab 80 2000 1333 3 0 0) = 39465228 :=
  total_step trial30_8 trial30slab8

private theorem trial30slab9 : slab 80 2000 1333 3 0 0 9 = 5870110 := by decide +kernel
private theorem trial30_10 : total 10 (slab 80 2000 1333 3 0 0) = 45335338 :=
  total_step trial30_9 trial30slab9

private theorem trial30slab10 : slab 80 2000 1333 3 0 0 10 = 6251700 := by decide +kernel
private theorem trial30_11 : total 11 (slab 80 2000 1333 3 0 0) = 51587038 :=
  total_step trial30_10 trial30slab10

private theorem trial30slab11 : slab 80 2000 1333 3 0 0 11 = 6662310 := by decide +kernel
private theorem trial30_12 : total 12 (slab 80 2000 1333 3 0 0) = 58249348 :=
  total_step trial30_11 trial30slab11

private theorem trial30slab12 : slab 80 2000 1333 3 0 0 12 = 7104967 := by decide +kernel
private theorem trial30_13 : total 13 (slab 80 2000 1333 3 0 0) = 65354315 :=
  total_step trial30_12 trial30slab12

private theorem trial30slab13 : slab 80 2000 1333 3 0 0 13 = 7582370 := by decide +kernel
private theorem trial30_14 : total 14 (slab 80 2000 1333 3 0 0) = 72936685 :=
  total_step trial30_13 trial30slab13

private theorem trial30slab14 : slab 80 2000 1333 3 0 0 14 = 8097854 := by decide +kernel
private theorem trial30_15 : total 15 (slab 80 2000 1333 3 0 0) = 81034539 :=
  total_step trial30_14 trial30slab14

private theorem trial30slab15 : slab 80 2000 1333 3 0 0 15 = 8654950 := by decide +kernel
private theorem trial30_16 : total 16 (slab 80 2000 1333 3 0 0) = 89689489 :=
  total_step trial30_15 trial30slab15

private theorem trial30slab16 : slab 80 2000 1333 3 0 0 16 = 9257742 := by decide +kernel
private theorem trial30_17 : total 17 (slab 80 2000 1333 3 0 0) = 98947231 :=
  total_step trial30_16 trial30slab16

private theorem trial30slab17 : slab 80 2000 1333 3 0 0 17 = 9910757 := by decide +kernel
private theorem trial30_18 : total 18 (slab 80 2000 1333 3 0 0) = 108857988 :=
  total_step trial30_17 trial30slab17

private theorem trial30slab18 : slab 80 2000 1333 3 0 0 18 = 10618538 := by decide +kernel
private theorem trial30_19 : total 19 (slab 80 2000 1333 3 0 0) = 119476526 :=
  total_step trial30_18 trial30slab18

private theorem trial30slab19 : slab 80 2000 1333 3 0 0 19 = 11387186 := by decide +kernel
private theorem trial30_20 : total 20 (slab 80 2000 1333 3 0 0) = 130863712 :=
  total_step trial30_19 trial30slab19

private theorem trial30slab20 : slab 80 2000 1333 3 0 0 20 = 12222504 := by decide +kernel
private theorem trial30_21 : total 21 (slab 80 2000 1333 3 0 0) = 143086216 :=
  total_step trial30_20 trial30slab20

private theorem trial30slab21 : slab 80 2000 1333 3 0 0 21 = 13131561 := by decide +kernel
private theorem trial30_22 : total 22 (slab 80 2000 1333 3 0 0) = 156217777 :=
  total_step trial30_21 trial30slab21

private theorem trial30slab22 : slab 80 2000 1333 3 0 0 22 = 14122103 := by decide +kernel
private theorem trial30_23 : total 23 (slab 80 2000 1333 3 0 0) = 170339880 :=
  total_step trial30_22 trial30slab22

private theorem trial30slab23 : slab 80 2000 1333 3 0 0 23 = 15202988 := by decide +kernel
private theorem trial30_24 : total 24 (slab 80 2000 1333 3 0 0) = 185542868 :=
  total_step trial30_23 trial30slab23

private theorem trial30slab24 : slab 80 2000 1333 3 0 0 24 = 16384239 := by decide +kernel
private theorem trial30_25 : total 25 (slab 80 2000 1333 3 0 0) = 201927107 :=
  total_step trial30_24 trial30slab24

private theorem trial30slab25 : slab 80 2000 1333 3 0 0 25 = 17676664 := by decide +kernel
private theorem trial30_26 : total 26 (slab 80 2000 1333 3 0 0) = 219603771 :=
  total_step trial30_25 trial30slab25

private theorem trial30slab26 : slab 80 2000 1333 3 0 0 26 = 19093522 := by decide +kernel
private theorem trial30_27 : total 27 (slab 80 2000 1333 3 0 0) = 238697293 :=
  total_step trial30_26 trial30slab26

private theorem trial30slab27 : slab 80 2000 1333 3 0 0 27 = 20648789 := by decide +kernel
private theorem trial30_28 : total 28 (slab 80 2000 1333 3 0 0) = 259346082 :=
  total_step trial30_27 trial30slab27

private theorem trial30slab28 : slab 80 2000 1333 3 0 0 28 = 22358993 := by decide +kernel
private theorem trial30_29 : total 29 (slab 80 2000 1333 3 0 0) = 281705075 :=
  total_step trial30_28 trial30slab28

private theorem trial30slab29 : slab 80 2000 1333 3 0 0 29 = 24243065 := by decide +kernel
private theorem trial30_30 : total 30 (slab 80 2000 1333 3 0 0) = 305948140 :=
  total_step trial30_29 trial30slab29

private theorem trial30slab30 : slab 80 2000 1333 3 0 0 30 = 26322023 := by decide +kernel
private theorem trial30_31 : total 31 (slab 80 2000 1333 3 0 0) = 332270163 :=
  total_step trial30_30 trial30slab30

private theorem trial30slab31 : slab 80 2000 1333 3 0 0 31 = 28620703 := by decide +kernel
private theorem trial30_32 : total 32 (slab 80 2000 1333 3 0 0) = 360890866 :=
  total_step trial30_31 trial30slab31

private theorem trial30slab32 : slab 80 2000 1333 3 0 0 32 = 31167541 := by decide +kernel
private theorem trial30_33 : total 33 (slab 80 2000 1333 3 0 0) = 392058407 :=
  total_step trial30_32 trial30slab32

private theorem trial30slab33 : slab 80 2000 1333 3 0 0 33 = 33994817 := by decide +kernel
private theorem trial30_34 : total 34 (slab 80 2000 1333 3 0 0) = 426053224 :=
  total_step trial30_33 trial30slab33

private theorem trial30slab34 : slab 80 2000 1333 3 0 0 34 = 37140197 := by decide +kernel
private theorem trial30_35 : total 35 (slab 80 2000 1333 3 0 0) = 463193421 :=
  total_step trial30_34 trial30slab34

private theorem trial30slab35 : slab 80 2000 1333 3 0 0 35 = 40648096 := by decide +kernel
private theorem trial30_36 : total 36 (slab 80 2000 1333 3 0 0) = 503841517 :=
  total_step trial30_35 trial30slab35

private theorem trial30slab36 : slab 80 2000 1333 3 0 0 36 = 44568957 := by decide +kernel
private theorem trial30_37 : total 37 (slab 80 2000 1333 3 0 0) = 548410474 :=
  total_step trial30_36 trial30slab36

private theorem trial30slab37 : slab 80 2000 1333 3 0 0 37 = 48962420 := by decide +kernel
private theorem trial30_38 : total 38 (slab 80 2000 1333 3 0 0) = 597372894 :=
  total_step trial30_37 trial30slab37

private theorem trial30slab38 : slab 80 2000 1333 3 0 0 38 = 53898487 := by decide +kernel
private theorem trial30_39 : total 39 (slab 80 2000 1333 3 0 0) = 651271381 :=
  total_step trial30_38 trial30slab38

private theorem trial30slab39 : slab 80 2000 1333 3 0 0 39 = 59459609 := by decide +kernel
private theorem trial30_40 : total 40 (slab 80 2000 1333 3 0 0) = 710730990 :=
  total_step trial30_39 trial30slab39

private theorem trial30slab40 : slab 80 2000 1333 3 0 0 40 = 65742668 := by decide +kernel
private theorem trial30_41 : total 41 (slab 80 2000 1333 3 0 0) = 776473658 :=
  total_step trial30_40 trial30slab40

private theorem trial30slab41 : slab 80 2000 1333 3 0 0 41 = 72862952 := by decide +kernel
private theorem trial30_42 : total 42 (slab 80 2000 1333 3 0 0) = 849336610 :=
  total_step trial30_41 trial30slab41

private theorem trial30slab42 : slab 80 2000 1333 3 0 0 42 = 80957938 := by decide +kernel
private theorem trial30_43 : total 43 (slab 80 2000 1333 3 0 0) = 930294548 :=
  total_step trial30_42 trial30slab42

private theorem trial30slab43 : slab 80 2000 1333 3 0 0 43 = 90192240 := by decide +kernel
private theorem trial30_44 : total 44 (slab 80 2000 1333 3 0 0) = 1020486788 :=
  total_step trial30_43 trial30slab43

private theorem trial30slab44 : slab 80 2000 1333 3 0 0 44 = 100763713 := by decide +kernel
private theorem trial30_45 : total 45 (slab 80 2000 1333 3 0 0) = 1121250501 :=
  total_step trial30_44 trial30slab44

private theorem trial30slab45 : slab 80 2000 1333 3 0 0 45 = 112910936 := by decide +kernel
private theorem trial30_46 : total 46 (slab 80 2000 1333 3 0 0) = 1234161437 :=
  total_step trial30_45 trial30slab45

private theorem trial30slab46 : slab 80 2000 1333 3 0 0 46 = 126924729 := by decide +kernel
private theorem trial30_47 : total 47 (slab 80 2000 1333 3 0 0) = 1361086166 :=
  total_step trial30_46 trial30slab46

private theorem trial30slab47 : slab 80 2000 1333 3 0 0 47 = 143159547 := by decide +kernel
private theorem trial30_48 : total 48 (slab 80 2000 1333 3 0 0) = 1504245713 :=
  total_step trial30_47 trial30slab47

private theorem trial30slab48 : slab 80 2000 1333 3 0 0 48 = 162052096 := by decide +kernel
private theorem trial30_49 : total 49 (slab 80 2000 1333 3 0 0) = 1666297809 :=
  total_step trial30_48 trial30slab48

private theorem trial30slab49 : slab 80 2000 1333 3 0 0 49 = 184141347 := by decide +kernel
private theorem trial30_50 : total 50 (slab 80 2000 1333 3 0 0) = 1850439156 :=
  total_step trial30_49 trial30slab49

private theorem trial30slab50 : slab 80 2000 1333 3 0 0 50 = 210098942 := by decide +kernel
private theorem trial30_51 : total 51 (slab 80 2000 1333 3 0 0) = 2060538098 :=
  total_step trial30_50 trial30slab50

private theorem trial30slab51 : slab 80 2000 1333 3 0 0 51 = 240767469 := by decide +kernel
private theorem trial30_52 : total 52 (slab 80 2000 1333 3 0 0) = 2301305567 :=
  total_step trial30_51 trial30slab51

private theorem trial30slab52 : slab 80 2000 1333 3 0 0 52 = 277210565 := by decide +kernel
private theorem trial30_53 : total 53 (slab 80 2000 1333 3 0 0) = 2578516132 :=
  total_step trial30_52 trial30slab52

private theorem trial30slab53 : slab 80 2000 1333 3 0 0 53 = 320783937 := by decide +kernel
private theorem trial30_54 : total 54 (slab 80 2000 1333 3 0 0) = 2899300069 :=
  total_step trial30_53 trial30slab53

private theorem trial30slab54 : slab 80 2000 1333 3 0 0 54 = 373228971 := by decide +kernel
private theorem trial30_55 : total 55 (slab 80 2000 1333 3 0 0) = 3272529040 :=
  total_step trial30_54 trial30slab54

private theorem trial30slab55 : slab 80 2000 1333 3 0 0 55 = 436804329 := by decide +kernel
private theorem trial30_56 : total 56 (slab 80 2000 1333 3 0 0) = 3709333369 :=
  total_step trial30_55 trial30slab55

private theorem trial30slab56 : slab 80 2000 1333 3 0 0 56 = 514469308 := by decide +kernel
private theorem trial30_57 : total 57 (slab 80 2000 1333 3 0 0) = 4223802677 :=
  total_step trial30_56 trial30slab56

private theorem trial30slab57 : slab 80 2000 1333 3 0 0 57 = 610142526 := by decide +kernel
private theorem trial30_58 : total 58 (slab 80 2000 1333 3 0 0) = 4833945203 :=
  total_step trial30_57 trial30slab57

private theorem trial30slab58 : slab 80 2000 1333 3 0 0 58 = 729075835 := by decide +kernel
private theorem trial30_59 : total 59 (slab 80 2000 1333 3 0 0) = 5563021038 :=
  total_step trial30_58 trial30slab58

private theorem trial30slab59 : slab 80 2000 1333 3 0 0 59 = 878397414 := by decide +kernel
private theorem trial30_60 : total 60 (slab 80 2000 1333 3 0 0) = 6441418452 :=
  total_step trial30_59 trial30slab59

private theorem trial30slab60 : slab 80 2000 1333 3 0 0 60 = 1067919380 := by decide +kernel
private theorem trial30_61 : total 61 (slab 80 2000 1333 3 0 0) = 7509337832 :=
  total_step trial30_60 trial30slab60

private theorem trial30slab61 : slab 80 2000 1333 3 0 0 61 = 1311358313 := by decide +kernel
private theorem trial30_62 : total 62 (slab 80 2000 1333 3 0 0) = 8820696145 :=
  total_step trial30_61 trial30slab61

private theorem trial30slab62 : slab 80 2000 1333 3 0 0 62 = 1628213762 := by decide +kernel
private theorem trial30_63 : total 63 (slab 80 2000 1333 3 0 0) = 10448909907 :=
  total_step trial30_62 trial30slab62

private theorem trial30slab63 : slab 80 2000 1333 3 0 0 63 = 2046731897 := by decide +kernel
private theorem trial30_64 : total 64 (slab 80 2000 1333 3 0 0) = 12495641804 :=
  total_step trial30_63 trial30slab63

private theorem trial30slab64 : slab 80 2000 1333 3 0 0 64 = 2608691808 := by decide +kernel
private theorem trial30_65 : total 65 (slab 80 2000 1333 3 0 0) = 15104333612 :=
  total_step trial30_64 trial30slab64

private theorem trial30slab65 : slab 80 2000 1333 3 0 0 65 = 3377346575 := by decide +kernel
private theorem trial30_66 : total 66 (slab 80 2000 1333 3 0 0) = 18481680187 :=
  total_step trial30_65 trial30slab65

private theorem trial30slab66 : slab 80 2000 1333 3 0 0 66 = 4451018750 := by decide +kernel
private theorem trial30_67 : total 67 (slab 80 2000 1333 3 0 0) = 22932698937 :=
  total_step trial30_66 trial30slab66

private theorem trial30slab67 : slab 80 2000 1333 3 0 0 67 = 5987189178 := by decide +kernel
private theorem trial30_68 : total 68 (slab 80 2000 1333 3 0 0) = 28919888115 :=
  total_step trial30_67 trial30slab67

private theorem trial30slab68 : slab 80 2000 1333 3 0 0 68 = 8246905274 := by decide +kernel
private theorem trial30_69 : total 69 (slab 80 2000 1333 3 0 0) = 37166793389 :=
  total_step trial30_68 trial30slab68

private theorem trial30slab69 : slab 80 2000 1333 3 0 0 69 = 11680473601 := by decide +kernel
private theorem trial30_70 : total 70 (slab 80 2000 1333 3 0 0) = 48847266990 :=
  total_step trial30_69 trial30slab69

private theorem trial30slab70 : slab 80 2000 1333 3 0 0 70 = 17101834788 := by decide +kernel
private theorem trial30_71 : total 71 (slab 80 2000 1333 3 0 0) = 65949101778 :=
  total_step trial30_70 trial30slab70

private theorem trial30slab71 : slab 80 2000 1333 3 0 0 71 = 26066406507 := by decide +kernel
private theorem trial30_72 : total 72 (slab 80 2000 1333 3 0 0) = 92015508285 :=
  total_step trial30_71 trial30slab71

private theorem trial30slab72 : slab 80 2000 1333 3 0 0 72 = 41753926351 := by decide +kernel
private theorem trial30_73 : total 73 (slab 80 2000 1333 3 0 0) = 133769434636 :=
  total_step trial30_72 trial30slab72

private theorem trial30slab73 : slab 80 2000 1333 3 0 0 73 = 71231037459 := by decide +kernel
private theorem trial30_74 : total 74 (slab 80 2000 1333 3 0 0) = 205000472095 :=
  total_step trial30_73 trial30slab73

private theorem trial30slab74 : slab 80 2000 1333 3 0 0 74 = 131965143280 := by decide +kernel
private theorem trial30_75 : total 75 (slab 80 2000 1333 3 0 0) = 336965615375 :=
  total_step trial30_74 trial30slab74

private theorem trial30slab75 : slab 80 2000 1333 3 0 0 75 = 273645390881 := by decide +kernel
private theorem trial30_76 : total 76 (slab 80 2000 1333 3 0 0) = 610611006256 :=
  total_step trial30_75 trial30slab75

private theorem trial30slab76 : slab 80 2000 1333 3 0 0 76 = 668153108605 := by decide +kernel
private theorem trial30_77 : total 77 (slab 80 2000 1333 3 0 0) = 1278764114861 :=
  total_step trial30_76 trial30slab76

private theorem trial30slab77 : slab 80 2000 1333 3 0 0 77 = 2115989043784 := by decide +kernel
private theorem trial30_78 : total 78 (slab 80 2000 1333 3 0 0) = 3394753158645 :=
  total_step trial30_77 trial30slab77

private theorem trial30slab78 : slab 80 2000 1333 3 0 0 78 = 11086858426266 := by decide +kernel
private theorem trial30_79 : total 79 (slab 80 2000 1333 3 0 0) = 14481611584911 :=
  total_step trial30_78 trial30slab78

private theorem trial30slab79 : slab 80 2000 1333 3 0 0 79 = 219671403085461 := by decide +kernel
private theorem trial30_80 : total 80 (slab 80 2000 1333 3 0 0) = 234153014670372 :=
  total_step trial30_79 trial30slab79

private theorem trial30slab80 : slab 80 2000 1333 3 0 0 80 = 224587322206366 := by decide +kernel
private theorem trial30_81 : total 81 (slab 80 2000 1333 3 0 0) = 458740336876738 :=
  total_step trial30_80 trial30slab80

private theorem trial30slab81 : slab 80 2000 1333 3 0 0 81 = 219671403085461 := by decide +kernel
private theorem trial30_82 : total 82 (slab 80 2000 1333 3 0 0) = 678411739962199 :=
  total_step trial30_81 trial30slab81

private theorem trial30slab82 : slab 80 2000 1333 3 0 0 82 = 11086858426266 := by decide +kernel
private theorem trial30_83 : total 83 (slab 80 2000 1333 3 0 0) = 689498598388465 :=
  total_step trial30_82 trial30slab82

private theorem trial30slab83 : slab 80 2000 1333 3 0 0 83 = 2115989043784 := by decide +kernel
private theorem trial30_84 : total 84 (slab 80 2000 1333 3 0 0) = 691614587432249 :=
  total_step trial30_83 trial30slab83

private theorem trial30slab84 : slab 80 2000 1333 3 0 0 84 = 668153108605 := by decide +kernel
private theorem trial30_85 : total 85 (slab 80 2000 1333 3 0 0) = 692282740540854 :=
  total_step trial30_84 trial30slab84

private theorem trial30slab85 : slab 80 2000 1333 3 0 0 85 = 273645390881 := by decide +kernel
private theorem trial30_86 : total 86 (slab 80 2000 1333 3 0 0) = 692556385931735 :=
  total_step trial30_85 trial30slab85

private theorem trial30slab86 : slab 80 2000 1333 3 0 0 86 = 131965143280 := by decide +kernel
private theorem trial30_87 : total 87 (slab 80 2000 1333 3 0 0) = 692688351075015 :=
  total_step trial30_86 trial30slab86

private theorem trial30slab87 : slab 80 2000 1333 3 0 0 87 = 71231037459 := by decide +kernel
private theorem trial30_88 : total 88 (slab 80 2000 1333 3 0 0) = 692759582112474 :=
  total_step trial30_87 trial30slab87

private theorem trial30slab88 : slab 80 2000 1333 3 0 0 88 = 41753926351 := by decide +kernel
private theorem trial30_89 : total 89 (slab 80 2000 1333 3 0 0) = 692801336038825 :=
  total_step trial30_88 trial30slab88

private theorem trial30slab89 : slab 80 2000 1333 3 0 0 89 = 26066406507 := by decide +kernel
private theorem trial30_90 : total 90 (slab 80 2000 1333 3 0 0) = 692827402445332 :=
  total_step trial30_89 trial30slab89

private theorem trial30slab90 : slab 80 2000 1333 3 0 0 90 = 17101834788 := by decide +kernel
private theorem trial30_91 : total 91 (slab 80 2000 1333 3 0 0) = 692844504280120 :=
  total_step trial30_90 trial30slab90

private theorem trial30slab91 : slab 80 2000 1333 3 0 0 91 = 11680473601 := by decide +kernel
private theorem trial30_92 : total 92 (slab 80 2000 1333 3 0 0) = 692856184753721 :=
  total_step trial30_91 trial30slab91

private theorem trial30slab92 : slab 80 2000 1333 3 0 0 92 = 8246905274 := by decide +kernel
private theorem trial30_93 : total 93 (slab 80 2000 1333 3 0 0) = 692864431658995 :=
  total_step trial30_92 trial30slab92

private theorem trial30slab93 : slab 80 2000 1333 3 0 0 93 = 5987189178 := by decide +kernel
private theorem trial30_94 : total 94 (slab 80 2000 1333 3 0 0) = 692870418848173 :=
  total_step trial30_93 trial30slab93

private theorem trial30slab94 : slab 80 2000 1333 3 0 0 94 = 4451018750 := by decide +kernel
private theorem trial30_95 : total 95 (slab 80 2000 1333 3 0 0) = 692874869866923 :=
  total_step trial30_94 trial30slab94

private theorem trial30slab95 : slab 80 2000 1333 3 0 0 95 = 3377346575 := by decide +kernel
private theorem trial30_96 : total 96 (slab 80 2000 1333 3 0 0) = 692878247213498 :=
  total_step trial30_95 trial30slab95

private theorem trial30slab96 : slab 80 2000 1333 3 0 0 96 = 2608691808 := by decide +kernel
private theorem trial30_97 : total 97 (slab 80 2000 1333 3 0 0) = 692880855905306 :=
  total_step trial30_96 trial30slab96

private theorem trial30slab97 : slab 80 2000 1333 3 0 0 97 = 2046731897 := by decide +kernel
private theorem trial30_98 : total 98 (slab 80 2000 1333 3 0 0) = 692882902637203 :=
  total_step trial30_97 trial30slab97

private theorem trial30slab98 : slab 80 2000 1333 3 0 0 98 = 1628213762 := by decide +kernel
private theorem trial30_99 : total 99 (slab 80 2000 1333 3 0 0) = 692884530850965 :=
  total_step trial30_98 trial30slab98

private theorem trial30slab99 : slab 80 2000 1333 3 0 0 99 = 1311358313 := by decide +kernel
private theorem trial30_100 : total 100 (slab 80 2000 1333 3 0 0) = 692885842209278 :=
  total_step trial30_99 trial30slab99

private theorem trial30slab100 : slab 80 2000 1333 3 0 0 100 = 1067919380 := by decide +kernel
private theorem trial30_101 : total 101 (slab 80 2000 1333 3 0 0) = 692886910128658 :=
  total_step trial30_100 trial30slab100

private theorem trial30slab101 : slab 80 2000 1333 3 0 0 101 = 878397414 := by decide +kernel
private theorem trial30_102 : total 102 (slab 80 2000 1333 3 0 0) = 692887788526072 :=
  total_step trial30_101 trial30slab101

private theorem trial30slab102 : slab 80 2000 1333 3 0 0 102 = 729075835 := by decide +kernel
private theorem trial30_103 : total 103 (slab 80 2000 1333 3 0 0) = 692888517601907 :=
  total_step trial30_102 trial30slab102

private theorem trial30slab103 : slab 80 2000 1333 3 0 0 103 = 610142526 := by decide +kernel
private theorem trial30_104 : total 104 (slab 80 2000 1333 3 0 0) = 692889127744433 :=
  total_step trial30_103 trial30slab103

private theorem trial30slab104 : slab 80 2000 1333 3 0 0 104 = 514469308 := by decide +kernel
private theorem trial30_105 : total 105 (slab 80 2000 1333 3 0 0) = 692889642213741 :=
  total_step trial30_104 trial30slab104

private theorem trial30slab105 : slab 80 2000 1333 3 0 0 105 = 436804329 := by decide +kernel
private theorem trial30_106 : total 106 (slab 80 2000 1333 3 0 0) = 692890079018070 :=
  total_step trial30_105 trial30slab105

private theorem trial30slab106 : slab 80 2000 1333 3 0 0 106 = 373228971 := by decide +kernel
private theorem trial30_107 : total 107 (slab 80 2000 1333 3 0 0) = 692890452247041 :=
  total_step trial30_106 trial30slab106

private theorem trial30slab107 : slab 80 2000 1333 3 0 0 107 = 320783937 := by decide +kernel
private theorem trial30_108 : total 108 (slab 80 2000 1333 3 0 0) = 692890773030978 :=
  total_step trial30_107 trial30slab107

private theorem trial30slab108 : slab 80 2000 1333 3 0 0 108 = 277210565 := by decide +kernel
private theorem trial30_109 : total 109 (slab 80 2000 1333 3 0 0) = 692891050241543 :=
  total_step trial30_108 trial30slab108

private theorem trial30slab109 : slab 80 2000 1333 3 0 0 109 = 240767469 := by decide +kernel
private theorem trial30_110 : total 110 (slab 80 2000 1333 3 0 0) = 692891291009012 :=
  total_step trial30_109 trial30slab109

private theorem trial30slab110 : slab 80 2000 1333 3 0 0 110 = 210098942 := by decide +kernel
private theorem trial30_111 : total 111 (slab 80 2000 1333 3 0 0) = 692891501107954 :=
  total_step trial30_110 trial30slab110

private theorem trial30slab111 : slab 80 2000 1333 3 0 0 111 = 184141347 := by decide +kernel
private theorem trial30_112 : total 112 (slab 80 2000 1333 3 0 0) = 692891685249301 :=
  total_step trial30_111 trial30slab111

private theorem trial30slab112 : slab 80 2000 1333 3 0 0 112 = 162052096 := by decide +kernel
private theorem trial30_113 : total 113 (slab 80 2000 1333 3 0 0) = 692891847301397 :=
  total_step trial30_112 trial30slab112

private theorem trial30slab113 : slab 80 2000 1333 3 0 0 113 = 143159547 := by decide +kernel
private theorem trial30_114 : total 114 (slab 80 2000 1333 3 0 0) = 692891990460944 :=
  total_step trial30_113 trial30slab113

private theorem trial30slab114 : slab 80 2000 1333 3 0 0 114 = 126924729 := by decide +kernel
private theorem trial30_115 : total 115 (slab 80 2000 1333 3 0 0) = 692892117385673 :=
  total_step trial30_114 trial30slab114

private theorem trial30slab115 : slab 80 2000 1333 3 0 0 115 = 112910936 := by decide +kernel
private theorem trial30_116 : total 116 (slab 80 2000 1333 3 0 0) = 692892230296609 :=
  total_step trial30_115 trial30slab115

private theorem trial30slab116 : slab 80 2000 1333 3 0 0 116 = 100763713 := by decide +kernel
private theorem trial30_117 : total 117 (slab 80 2000 1333 3 0 0) = 692892331060322 :=
  total_step trial30_116 trial30slab116

private theorem trial30slab117 : slab 80 2000 1333 3 0 0 117 = 90192240 := by decide +kernel
private theorem trial30_118 : total 118 (slab 80 2000 1333 3 0 0) = 692892421252562 :=
  total_step trial30_117 trial30slab117

private theorem trial30slab118 : slab 80 2000 1333 3 0 0 118 = 80957938 := by decide +kernel
private theorem trial30_119 : total 119 (slab 80 2000 1333 3 0 0) = 692892502210500 :=
  total_step trial30_118 trial30slab118

private theorem trial30slab119 : slab 80 2000 1333 3 0 0 119 = 72862952 := by decide +kernel
private theorem trial30_120 : total 120 (slab 80 2000 1333 3 0 0) = 692892575073452 :=
  total_step trial30_119 trial30slab119

private theorem trial30slab120 : slab 80 2000 1333 3 0 0 120 = 65742668 := by decide +kernel
private theorem trial30_121 : total 121 (slab 80 2000 1333 3 0 0) = 692892640816120 :=
  total_step trial30_120 trial30slab120

private theorem trial30slab121 : slab 80 2000 1333 3 0 0 121 = 59459609 := by decide +kernel
private theorem trial30_122 : total 122 (slab 80 2000 1333 3 0 0) = 692892700275729 :=
  total_step trial30_121 trial30slab121

private theorem trial30slab122 : slab 80 2000 1333 3 0 0 122 = 53898487 := by decide +kernel
private theorem trial30_123 : total 123 (slab 80 2000 1333 3 0 0) = 692892754174216 :=
  total_step trial30_122 trial30slab122

private theorem trial30slab123 : slab 80 2000 1333 3 0 0 123 = 48962420 := by decide +kernel
private theorem trial30_124 : total 124 (slab 80 2000 1333 3 0 0) = 692892803136636 :=
  total_step trial30_123 trial30slab123

private theorem trial30slab124 : slab 80 2000 1333 3 0 0 124 = 44568957 := by decide +kernel
private theorem trial30_125 : total 125 (slab 80 2000 1333 3 0 0) = 692892847705593 :=
  total_step trial30_124 trial30slab124

private theorem trial30slab125 : slab 80 2000 1333 3 0 0 125 = 40648096 := by decide +kernel
private theorem trial30_126 : total 126 (slab 80 2000 1333 3 0 0) = 692892888353689 :=
  total_step trial30_125 trial30slab125

private theorem trial30slab126 : slab 80 2000 1333 3 0 0 126 = 37140197 := by decide +kernel
private theorem trial30_127 : total 127 (slab 80 2000 1333 3 0 0) = 692892925493886 :=
  total_step trial30_126 trial30slab126

private theorem trial30slab127 : slab 80 2000 1333 3 0 0 127 = 33994817 := by decide +kernel
private theorem trial30_128 : total 128 (slab 80 2000 1333 3 0 0) = 692892959488703 :=
  total_step trial30_127 trial30slab127

private theorem trial30slab128 : slab 80 2000 1333 3 0 0 128 = 31167541 := by decide +kernel
private theorem trial30_129 : total 129 (slab 80 2000 1333 3 0 0) = 692892990656244 :=
  total_step trial30_128 trial30slab128

private theorem trial30slab129 : slab 80 2000 1333 3 0 0 129 = 28620703 := by decide +kernel
private theorem trial30_130 : total 130 (slab 80 2000 1333 3 0 0) = 692893019276947 :=
  total_step trial30_129 trial30slab129

private theorem trial30slab130 : slab 80 2000 1333 3 0 0 130 = 26322023 := by decide +kernel
private theorem trial30_131 : total 131 (slab 80 2000 1333 3 0 0) = 692893045598970 :=
  total_step trial30_130 trial30slab130

private theorem trial30slab131 : slab 80 2000 1333 3 0 0 131 = 24243065 := by decide +kernel
private theorem trial30_132 : total 132 (slab 80 2000 1333 3 0 0) = 692893069842035 :=
  total_step trial30_131 trial30slab131

private theorem trial30slab132 : slab 80 2000 1333 3 0 0 132 = 22358993 := by decide +kernel
private theorem trial30_133 : total 133 (slab 80 2000 1333 3 0 0) = 692893092201028 :=
  total_step trial30_132 trial30slab132

private theorem trial30slab133 : slab 80 2000 1333 3 0 0 133 = 20648789 := by decide +kernel
private theorem trial30_134 : total 134 (slab 80 2000 1333 3 0 0) = 692893112849817 :=
  total_step trial30_133 trial30slab133

private theorem trial30slab134 : slab 80 2000 1333 3 0 0 134 = 19093522 := by decide +kernel
private theorem trial30_135 : total 135 (slab 80 2000 1333 3 0 0) = 692893131943339 :=
  total_step trial30_134 trial30slab134

private theorem trial30slab135 : slab 80 2000 1333 3 0 0 135 = 17676664 := by decide +kernel
private theorem trial30_136 : total 136 (slab 80 2000 1333 3 0 0) = 692893149620003 :=
  total_step trial30_135 trial30slab135

private theorem trial30slab136 : slab 80 2000 1333 3 0 0 136 = 16384239 := by decide +kernel
private theorem trial30_137 : total 137 (slab 80 2000 1333 3 0 0) = 692893166004242 :=
  total_step trial30_136 trial30slab136

private theorem trial30slab137 : slab 80 2000 1333 3 0 0 137 = 15202988 := by decide +kernel
private theorem trial30_138 : total 138 (slab 80 2000 1333 3 0 0) = 692893181207230 :=
  total_step trial30_137 trial30slab137

private theorem trial30slab138 : slab 80 2000 1333 3 0 0 138 = 14122103 := by decide +kernel
private theorem trial30_139 : total 139 (slab 80 2000 1333 3 0 0) = 692893195329333 :=
  total_step trial30_138 trial30slab138

private theorem trial30slab139 : slab 80 2000 1333 3 0 0 139 = 13131561 := by decide +kernel
private theorem trial30_140 : total 140 (slab 80 2000 1333 3 0 0) = 692893208460894 :=
  total_step trial30_139 trial30slab139

private theorem trial30slab140 : slab 80 2000 1333 3 0 0 140 = 12222504 := by decide +kernel
private theorem trial30_141 : total 141 (slab 80 2000 1333 3 0 0) = 692893220683398 :=
  total_step trial30_140 trial30slab140

private theorem trial30slab141 : slab 80 2000 1333 3 0 0 141 = 11387186 := by decide +kernel
private theorem trial30_142 : total 142 (slab 80 2000 1333 3 0 0) = 692893232070584 :=
  total_step trial30_141 trial30slab141

private theorem trial30slab142 : slab 80 2000 1333 3 0 0 142 = 10618538 := by decide +kernel
private theorem trial30_143 : total 143 (slab 80 2000 1333 3 0 0) = 692893242689122 :=
  total_step trial30_142 trial30slab142

private theorem trial30slab143 : slab 80 2000 1333 3 0 0 143 = 9910757 := by decide +kernel
private theorem trial30_144 : total 144 (slab 80 2000 1333 3 0 0) = 692893252599879 :=
  total_step trial30_143 trial30slab143

private theorem trial30slab144 : slab 80 2000 1333 3 0 0 144 = 9257742 := by decide +kernel
private theorem trial30_145 : total 145 (slab 80 2000 1333 3 0 0) = 692893261857621 :=
  total_step trial30_144 trial30slab144

private theorem trial30slab145 : slab 80 2000 1333 3 0 0 145 = 8654950 := by decide +kernel
private theorem trial30_146 : total 146 (slab 80 2000 1333 3 0 0) = 692893270512571 :=
  total_step trial30_145 trial30slab145

private theorem trial30slab146 : slab 80 2000 1333 3 0 0 146 = 8097854 := by decide +kernel
private theorem trial30_147 : total 147 (slab 80 2000 1333 3 0 0) = 692893278610425 :=
  total_step trial30_146 trial30slab146

private theorem trial30slab147 : slab 80 2000 1333 3 0 0 147 = 7582370 := by decide +kernel
private theorem trial30_148 : total 148 (slab 80 2000 1333 3 0 0) = 692893286192795 :=
  total_step trial30_147 trial30slab147

private theorem trial30slab148 : slab 80 2000 1333 3 0 0 148 = 7104967 := by decide +kernel
private theorem trial30_149 : total 149 (slab 80 2000 1333 3 0 0) = 692893293297762 :=
  total_step trial30_148 trial30slab148

private theorem trial30slab149 : slab 80 2000 1333 3 0 0 149 = 6662310 := by decide +kernel
private theorem trial30_150 : total 150 (slab 80 2000 1333 3 0 0) = 692893299960072 :=
  total_step trial30_149 trial30slab149

private theorem trial30slab150 : slab 80 2000 1333 3 0 0 150 = 6251700 := by decide +kernel
private theorem trial30_151 : total 151 (slab 80 2000 1333 3 0 0) = 692893306211772 :=
  total_step trial30_150 trial30slab150

private theorem trial30slab151 : slab 80 2000 1333 3 0 0 151 = 5870110 := by decide +kernel
private theorem trial30_152 : total 152 (slab 80 2000 1333 3 0 0) = 692893312081882 :=
  total_step trial30_151 trial30slab151

private theorem trial30slab152 : slab 80 2000 1333 3 0 0 152 = 5515495 := by decide +kernel
private theorem trial30_153 : total 153 (slab 80 2000 1333 3 0 0) = 692893317597377 :=
  total_step trial30_152 trial30slab152

private theorem trial30slab153 : slab 80 2000 1333 3 0 0 153 = 5185670 := by decide +kernel
private theorem trial30_154 : total 154 (slab 80 2000 1333 3 0 0) = 692893322783047 :=
  total_step trial30_153 trial30slab153

private theorem trial30slab154 : slab 80 2000 1333 3 0 0 154 = 4878442 := by decide +kernel
private theorem trial30_155 : total 155 (slab 80 2000 1333 3 0 0) = 692893327661489 :=
  total_step trial30_154 trial30slab154

private theorem trial30slab155 : slab 80 2000 1333 3 0 0 155 = 4592260 := by decide +kernel
private theorem trial30_156 : total 156 (slab 80 2000 1333 3 0 0) = 692893332253749 :=
  total_step trial30_155 trial30slab155

private theorem trial30slab156 : slab 80 2000 1333 3 0 0 156 = 4325105 := by decide +kernel
private theorem trial30_157 : total 157 (slab 80 2000 1333 3 0 0) = 692893336578854 :=
  total_step trial30_156 trial30slab156

private theorem trial30slab157 : slab 80 2000 1333 3 0 0 157 = 4076219 := by decide +kernel
private theorem trial30_158 : total 158 (slab 80 2000 1333 3 0 0) = 692893340655073 :=
  total_step trial30_157 trial30slab157

private theorem trial30slab158 : slab 80 2000 1333 3 0 0 158 = 3843404 := by decide +kernel
private theorem trial30_159 : total 159 (slab 80 2000 1333 3 0 0) = 692893344498477 :=
  total_step trial30_158 trial30slab158

private theorem trial30slab159 : slab 80 2000 1333 3 0 0 159 = 3625966 := by decide +kernel
private theorem trial30_160 : total 160 (slab 80 2000 1333 3 0 0) = 692893348124443 :=
  total_step trial30_159 trial30slab159

private theorem trial30slab160 : slab 80 2000 1333 3 0 0 160 = 3422667 := by decide +kernel
private theorem trial30_161 : total 161 (slab 80 2000 1333 3 0 0) = 692893351547110 :=
  total_step trial30_160 trial30slab160

theorem trial30 : part 80 2000 1333 3 0 0 = 692893351547110 := trial30_161

end LJ.Exact
