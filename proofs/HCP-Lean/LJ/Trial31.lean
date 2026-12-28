import LJ.Step

/-! One coset of the sharp trial point. -/
namespace LJ.Exact
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem trial31_0 : total 0 (slab 80 2000 1333 3 0 1) = 0 := rfl

private theorem trial31slab0 : slab 80 2000 1333 3 0 1 0 = 3495684 := by decide +kernel
private theorem trial31_1 : total 1 (slab 80 2000 1333 3 0 1) = 3495684 :=
  total_step trial31_0 trial31slab0

private theorem trial31slab1 : slab 80 2000 1333 3 0 1 1 = 3703856 := by decide +kernel
private theorem trial31_2 : total 2 (slab 80 2000 1333 3 0 1) = 7199540 :=
  total_step trial31_1 trial31slab1

private theorem trial31slab2 : slab 80 2000 1333 3 0 1 2 = 3926454 := by decide +kernel
private theorem trial31_3 : total 3 (slab 80 2000 1333 3 0 1) = 11125994 :=
  total_step trial31_2 trial31slab2

private theorem trial31slab3 : slab 80 2000 1333 3 0 1 3 = 4164532 := by decide +kernel
private theorem trial31_4 : total 4 (slab 80 2000 1333 3 0 1) = 15290526 :=
  total_step trial31_3 trial31slab3

private theorem trial31slab4 : slab 80 2000 1333 3 0 1 4 = 4419688 := by decide +kernel
private theorem trial31_5 : total 5 (slab 80 2000 1333 3 0 1) = 19710214 :=
  total_step trial31_4 trial31slab4

private theorem trial31slab5 : slab 80 2000 1333 3 0 1 5 = 4693134 := by decide +kernel
private theorem trial31_6 : total 6 (slab 80 2000 1333 3 0 1) = 24403348 :=
  total_step trial31_5 trial31slab5

private theorem trial31slab6 : slab 80 2000 1333 3 0 1 6 = 4986594 := by decide +kernel
private theorem trial31_7 : total 7 (slab 80 2000 1333 3 0 1) = 29389942 :=
  total_step trial31_6 trial31slab6

private theorem trial31slab7 : slab 80 2000 1333 3 0 1 7 = 5301249 := by decide +kernel
private theorem trial31_8 : total 8 (slab 80 2000 1333 3 0 1) = 34691191 :=
  total_step trial31_7 trial31slab7

private theorem trial31slab8 : slab 80 2000 1333 3 0 1 8 = 5639311 := by decide +kernel
private theorem trial31_9 : total 9 (slab 80 2000 1333 3 0 1) = 40330502 :=
  total_step trial31_8 trial31slab8

private theorem trial31slab9 : slab 80 2000 1333 3 0 1 9 = 6002898 := by decide +kernel
private theorem trial31_10 : total 10 (slab 80 2000 1333 3 0 1) = 46333400 :=
  total_step trial31_9 trial31slab9

private theorem trial31slab10 : slab 80 2000 1333 3 0 1 10 = 6394052 := by decide +kernel
private theorem trial31_11 : total 11 (slab 80 2000 1333 3 0 1) = 52727452 :=
  total_step trial31_10 trial31slab10

private theorem trial31slab11 : slab 80 2000 1333 3 0 1 11 = 6815443 := by decide +kernel
private theorem trial31_12 : total 12 (slab 80 2000 1333 3 0 1) = 59542895 :=
  total_step trial31_11 trial31slab11

private theorem trial31slab12 : slab 80 2000 1333 3 0 1 12 = 7269381 := by decide +kernel
private theorem trial31_13 : total 13 (slab 80 2000 1333 3 0 1) = 66812276 :=
  total_step trial31_12 trial31slab12

private theorem trial31slab13 : slab 80 2000 1333 3 0 1 13 = 7759242 := by decide +kernel
private theorem trial31_14 : total 14 (slab 80 2000 1333 3 0 1) = 74571518 :=
  total_step trial31_13 trial31slab13

private theorem trial31slab14 : slab 80 2000 1333 3 0 1 14 = 8288622 := by decide +kernel
private theorem trial31_15 : total 15 (slab 80 2000 1333 3 0 1) = 82860140 :=
  total_step trial31_14 trial31slab14

private theorem trial31slab15 : slab 80 2000 1333 3 0 1 15 = 8860753 := by decide +kernel
private theorem trial31_16 : total 16 (slab 80 2000 1333 3 0 1) = 91720893 :=
  total_step trial31_15 trial31slab15

private theorem trial31slab16 : slab 80 2000 1333 3 0 1 16 = 9479801 := by decide +kernel
private theorem trial31_17 : total 17 (slab 80 2000 1333 3 0 1) = 101200694 :=
  total_step trial31_16 trial31slab16

private theorem trial31slab17 : slab 80 2000 1333 3 0 1 17 = 10150737 := by decide +kernel
private theorem trial31_18 : total 18 (slab 80 2000 1333 3 0 1) = 111351431 :=
  total_step trial31_17 trial31slab17

private theorem trial31slab18 : slab 80 2000 1333 3 0 1 18 = 10878514 := by decide +kernel
private theorem trial31_19 : total 19 (slab 80 2000 1333 3 0 1) = 122229945 :=
  total_step trial31_18 trial31slab18

private theorem trial31slab19 : slab 80 2000 1333 3 0 1 19 = 11668664 := by decide +kernel
private theorem trial31_20 : total 20 (slab 80 2000 1333 3 0 1) = 133898609 :=
  total_step trial31_19 trial31slab19

private theorem trial31slab20 : slab 80 2000 1333 3 0 1 20 = 12528075 := by decide +kernel
private theorem trial31_21 : total 21 (slab 80 2000 1333 3 0 1) = 146426684 :=
  total_step trial31_20 trial31slab20

private theorem trial31slab21 : slab 80 2000 1333 3 0 1 21 = 13463526 := by decide +kernel
private theorem trial31_22 : total 22 (slab 80 2000 1333 3 0 1) = 159890210 :=
  total_step trial31_21 trial31slab21

private theorem trial31slab22 : slab 80 2000 1333 3 0 1 22 = 14483272 := by decide +kernel
private theorem trial31_23 : total 23 (slab 80 2000 1333 3 0 1) = 174373482 :=
  total_step trial31_22 trial31slab22

private theorem trial31slab23 : slab 80 2000 1333 3 0 1 23 = 15596548 := by decide +kernel
private theorem trial31_24 : total 24 (slab 80 2000 1333 3 0 1) = 189970030 :=
  total_step trial31_23 trial31slab23

private theorem trial31slab24 : slab 80 2000 1333 3 0 1 24 = 16813794 := by decide +kernel
private theorem trial31_25 : total 25 (slab 80 2000 1333 3 0 1) = 206783824 :=
  total_step trial31_24 trial31slab24

private theorem trial31slab25 : slab 80 2000 1333 3 0 1 25 = 18146416 := by decide +kernel
private theorem trial31_26 : total 26 (slab 80 2000 1333 3 0 1) = 224930240 :=
  total_step trial31_25 trial31slab25

private theorem trial31slab26 : slab 80 2000 1333 3 0 1 26 = 19607824 := by decide +kernel
private theorem trial31_27 : total 27 (slab 80 2000 1333 3 0 1) = 244538064 :=
  total_step trial31_26 trial31slab26

private theorem trial31slab27 : slab 80 2000 1333 3 0 1 27 = 21212730 := by decide +kernel
private theorem trial31_28 : total 28 (slab 80 2000 1333 3 0 1) = 265750794 :=
  total_step trial31_27 trial31slab27

private theorem trial31slab28 : slab 80 2000 1333 3 0 1 28 = 22979060 := by decide +kernel
private theorem trial31_29 : total 29 (slab 80 2000 1333 3 0 1) = 288729854 :=
  total_step trial31_28 trial31slab28

private theorem trial31slab29 : slab 80 2000 1333 3 0 1 29 = 24925569 := by decide +kernel
private theorem trial31_30 : total 30 (slab 80 2000 1333 3 0 1) = 313655423 :=
  total_step trial31_29 trial31slab29

private theorem trial31slab30 : slab 80 2000 1333 3 0 1 30 = 27074998 := by decide +kernel
private theorem trial31_31 : total 31 (slab 80 2000 1333 3 0 1) = 340730421 :=
  total_step trial31_30 trial31slab30

private theorem trial31slab31 : slab 80 2000 1333 3 0 1 31 = 29453016 := by decide +kernel
private theorem trial31_32 : total 32 (slab 80 2000 1333 3 0 1) = 370183437 :=
  total_step trial31_31 trial31slab31

private theorem trial31slab32 : slab 80 2000 1333 3 0 1 32 = 32089427 := by decide +kernel
private theorem trial31_33 : total 33 (slab 80 2000 1333 3 0 1) = 402272864 :=
  total_step trial31_32 trial31slab32

private theorem trial31slab33 : slab 80 2000 1333 3 0 1 33 = 35018682 := by decide +kernel
private theorem trial31_34 : total 34 (slab 80 2000 1333 3 0 1) = 437291546 :=
  total_step trial31_33 trial31slab33

private theorem trial31slab34 : slab 80 2000 1333 3 0 1 34 = 38279597 := by decide +kernel
private theorem trial31_35 : total 35 (slab 80 2000 1333 3 0 1) = 475571143 :=
  total_step trial31_34 trial31slab34

private theorem trial31slab35 : slab 80 2000 1333 3 0 1 35 = 41919135 := by decide +kernel
private theorem trial31_36 : total 36 (slab 80 2000 1333 3 0 1) = 517490278 :=
  total_step trial31_35 trial31slab35

private theorem trial31slab36 : slab 80 2000 1333 3 0 1 36 = 45990472 := by decide +kernel
private theorem trial31_37 : total 37 (slab 80 2000 1333 3 0 1) = 563480750 :=
  total_step trial31_36 trial31slab36

private theorem trial31slab37 : slab 80 2000 1333 3 0 1 37 = 50556482 := by decide +kernel
private theorem trial31_38 : total 38 (slab 80 2000 1333 3 0 1) = 614037232 :=
  total_step trial31_37 trial31slab37

private theorem trial31slab38 : slab 80 2000 1333 3 0 1 38 = 55691042 := by decide +kernel
private theorem trial31_39 : total 39 (slab 80 2000 1333 3 0 1) = 669728274 :=
  total_step trial31_38 trial31slab38

private theorem trial31slab39 : slab 80 2000 1333 3 0 1 39 = 61480858 := by decide +kernel
private theorem trial31_40 : total 40 (slab 80 2000 1333 3 0 1) = 731209132 :=
  total_step trial31_39 trial31slab39

private theorem trial31slab40 : slab 80 2000 1333 3 0 1 40 = 68029123 := by decide +kernel
private theorem trial31_41 : total 41 (slab 80 2000 1333 3 0 1) = 799238255 :=
  total_step trial31_40 trial31slab40

private theorem trial31slab41 : slab 80 2000 1333 3 0 1 41 = 75457691 := by decide +kernel
private theorem trial31_42 : total 42 (slab 80 2000 1333 3 0 1) = 874695946 :=
  total_step trial31_41 trial31slab41

private theorem trial31slab42 : slab 80 2000 1333 3 0 1 42 = 83912929 := by decide +kernel
private theorem trial31_43 : total 43 (slab 80 2000 1333 3 0 1) = 958608875 :=
  total_step trial31_42 trial31slab42

private theorem trial31slab43 : slab 80 2000 1333 3 0 1 43 = 93568845 := by decide +kernel
private theorem trial31_44 : total 44 (slab 80 2000 1333 3 0 1) = 1052177720 :=
  total_step trial31_43 trial31slab43

private theorem trial31slab44 : slab 80 2000 1333 3 0 1 44 = 104636608 := by decide +kernel
private theorem trial31_45 : total 45 (slab 80 2000 1333 3 0 1) = 1156814328 :=
  total_step trial31_44 trial31slab44

private theorem trial31slab45 : slab 80 2000 1333 3 0 1 45 = 117370594 := by decide +kernel
private theorem trial31_46 : total 46 (slab 80 2000 1333 3 0 1) = 1274184922 :=
  total_step trial31_45 trial31slab45

private theorem trial31slab46 : slab 80 2000 1333 3 0 1 46 = 132081715 := by decide +kernel
private theorem trial31_47 : total 47 (slab 80 2000 1333 3 0 1) = 1406266637 :=
  total_step trial31_46 trial31slab46

private theorem trial31slab47 : slab 80 2000 1333 3 0 1 47 = 149149193 := by decide +kernel
private theorem trial31_48 : total 48 (slab 80 2000 1333 3 0 1) = 1555415830 :=
  total_step trial31_47 trial31slab47

private theorem trial31slab48 : slab 80 2000 1333 3 0 1 48 = 169041357 := by decide +kernel
private theorem trial31_49 : total 49 (slab 80 2000 1333 3 0 1) = 1724457187 :=
  total_step trial31_48 trial31slab48

private theorem trial31slab49 : slab 80 2000 1333 3 0 1 49 = 192337561 := by decide +kernel
private theorem trial31_50 : total 50 (slab 80 2000 1333 3 0 1) = 1916794748 :=
  total_step trial31_49 trial31slab49

private theorem trial31slab50 : slab 80 2000 1333 3 0 1 50 = 219761933 := by decide +kernel
private theorem trial31_51 : total 51 (slab 80 2000 1333 3 0 1) = 2136556681 :=
  total_step trial31_50 trial31slab50

private theorem trial31slab51 : slab 80 2000 1333 3 0 1 51 = 252224049 := by decide +kernel
private theorem trial31_52 : total 52 (slab 80 2000 1333 3 0 1) = 2388780730 :=
  total_step trial31_51 trial31slab51

private theorem trial31slab52 : slab 80 2000 1333 3 0 1 52 = 290876255 := by decide +kernel
private theorem trial31_53 : total 53 (slab 80 2000 1333 3 0 1) = 2679656985 :=
  total_step trial31_52 trial31slab52

private theorem trial31slab53 : slab 80 2000 1333 3 0 1 53 = 337190646 := by decide +kernel
private theorem trial31_54 : total 54 (slab 80 2000 1333 3 0 1) = 3016847631 :=
  total_step trial31_53 trial31slab53

private theorem trial31slab54 : slab 80 2000 1333 3 0 1 54 = 393064444 := by decide +kernel
private theorem trial31_55 : total 55 (slab 80 2000 1333 3 0 1) = 3409912075 :=
  total_step trial31_54 trial31slab54

private theorem trial31slab55 : slab 80 2000 1333 3 0 1 55 = 460966042 := by decide +kernel
private theorem trial31_56 : total 56 (slab 80 2000 1333 3 0 1) = 3870878117 :=
  total_step trial31_55 trial31slab55

private theorem trial31slab56 : slab 80 2000 1333 3 0 1 56 = 544141330 := by decide +kernel
private theorem trial31_57 : total 57 (slab 80 2000 1333 3 0 1) = 4415019447 :=
  total_step trial31_56 trial31slab56

private theorem trial31slab57 : slab 80 2000 1333 3 0 1 57 = 646904784 := by decide +kernel
private theorem trial31_58 : total 58 (slab 80 2000 1333 3 0 1) = 5061924231 :=
  total_step trial31_57 trial31slab57

private theorem trial31slab58 : slab 80 2000 1333 3 0 1 58 = 775062196 := by decide +kernel
private theorem trial31_59 : total 59 (slab 80 2000 1333 3 0 1) = 5836986427 :=
  total_step trial31_58 trial31slab58

private theorem trial31slab59 : slab 80 2000 1333 3 0 1 59 = 936530498 := by decide +kernel
private theorem trial31_60 : total 60 (slab 80 2000 1333 3 0 1) = 6773516925 :=
  total_step trial31_59 trial31slab59

private theorem trial31slab60 : slab 80 2000 1333 3 0 1 60 = 1142261618 := by decide +kernel
private theorem trial31_61 : total 61 (slab 80 2000 1333 3 0 1) = 7915778543 :=
  total_step trial31_60 trial31slab60

private theorem trial31slab61 : slab 80 2000 1333 3 0 1 61 = 1407648299 := by decide +kernel
private theorem trial31_62 : total 62 (slab 80 2000 1333 3 0 1) = 9323426842 :=
  total_step trial31_61 trial31slab61

private theorem trial31slab62 : slab 80 2000 1333 3 0 1 62 = 1754705651 := by decide +kernel
private theorem trial31_63 : total 63 (slab 80 2000 1333 3 0 1) = 11078132493 :=
  total_step trial31_62 trial31slab62

private theorem trial31slab63 : slab 80 2000 1333 3 0 1 63 = 2215538541 := by decide +kernel
private theorem trial31_64 : total 64 (slab 80 2000 1333 3 0 1) = 13293671034 :=
  total_step trial31_63 trial31slab63

private theorem trial31slab64 : slab 80 2000 1333 3 0 1 64 = 2837989496 := by decide +kernel
private theorem trial31_65 : total 65 (slab 80 2000 1333 3 0 1) = 16131660530 :=
  total_step trial31_64 trial31slab64

private theorem trial31slab65 : slab 80 2000 1333 3 0 1 65 = 3695104611 := by decide +kernel
private theorem trial31_66 : total 66 (slab 80 2000 1333 3 0 1) = 19826765141 :=
  total_step trial31_65 trial31slab65

private theorem trial31slab66 : slab 80 2000 1333 3 0 1 66 = 4901517661 := by decide +kernel
private theorem trial31_67 : total 67 (slab 80 2000 1333 3 0 1) = 24728282802 :=
  total_step trial31_66 trial31slab66

private theorem trial31slab67 : slab 80 2000 1333 3 0 1 67 = 6642849958 := by decide +kernel
private theorem trial31_68 : total 68 (slab 80 2000 1333 3 0 1) = 31371132760 :=
  total_step trial31_67 trial31slab67

private theorem trial31slab68 : slab 80 2000 1333 3 0 1 68 = 9230698723 := by decide +kernel
private theorem trial31_69 : total 69 (slab 80 2000 1333 3 0 1) = 40601831483 :=
  total_step trial31_68 trial31slab68

private theorem trial31slab69 : slab 80 2000 1333 3 0 1 69 = 13210542570 := by decide +kernel
private theorem trial31_70 : total 70 (slab 80 2000 1333 3 0 1) = 53812374053 :=
  total_step trial31_69 trial31slab69

private theorem trial31slab70 : slab 80 2000 1333 3 0 1 70 = 19585693562 := by decide +kernel
private theorem trial31_71 : total 71 (slab 80 2000 1333 3 0 1) = 73398067615 :=
  total_step trial31_70 trial31slab70

private theorem trial31slab71 : slab 80 2000 1333 3 0 1 71 = 30314132646 := by decide +kernel
private theorem trial31_72 : total 72 (slab 80 2000 1333 3 0 1) = 103712200261 :=
  total_step trial31_71 trial31slab71

private theorem trial31slab72 : slab 80 2000 1333 3 0 1 72 = 49503116916 := by decide +kernel
private theorem trial31_73 : total 73 (slab 80 2000 1333 3 0 1) = 153215317177 :=
  total_step trial31_72 trial31slab72

private theorem trial31slab73 : slab 80 2000 1333 3 0 1 73 = 86581977759 := by decide +kernel
private theorem trial31_74 : total 74 (slab 80 2000 1333 3 0 1) = 239797294936 :=
  total_step trial31_73 trial31slab73

private theorem trial31slab74 : slab 80 2000 1333 3 0 1 74 = 165864636389 := by decide +kernel
private theorem trial31_75 : total 75 (slab 80 2000 1333 3 0 1) = 405661931325 :=
  total_step trial31_74 trial31slab74

private theorem trial31slab75 : slab 80 2000 1333 3 0 1 75 = 360605542373 := by decide +kernel
private theorem trial31_76 : total 76 (slab 80 2000 1333 3 0 1) = 766267473698 :=
  total_step trial31_75 trial31slab75

private theorem trial31slab76 : slab 80 2000 1333 3 0 1 76 = 945906209963 := by decide +kernel
private theorem trial31_77 : total 77 (slab 80 2000 1333 3 0 1) = 1712173683661 :=
  total_step trial31_76 trial31slab76

private theorem trial31slab77 : slab 80 2000 1333 3 0 1 77 = 3363309424339 := by decide +kernel
private theorem trial31_78 : total 78 (slab 80 2000 1333 3 0 1) = 5075483108000 :=
  total_step trial31_77 trial31slab77

private theorem trial31slab78 : slab 80 2000 1333 3 0 1 78 = 20211783621287 := by decide +kernel
private theorem trial31_79 : total 79 (slab 80 2000 1333 3 0 1) = 25287266729287 :=
  total_step trial31_78 trial31slab78

private theorem trial31slab79 : slab 80 2000 1333 3 0 1 79 = 256421112482009 := by decide +kernel
private theorem trial31_80 : total 80 (slab 80 2000 1333 3 0 1) = 281708379211296 :=
  total_step trial31_79 trial31slab79

private theorem trial31slab80 : slab 80 2000 1333 3 0 1 80 = 419277289264483 := by decide +kernel
private theorem trial31_81 : total 81 (slab 80 2000 1333 3 0 1) = 700985668475779 :=
  total_step trial31_80 trial31slab80

private theorem trial31slab81 : slab 80 2000 1333 3 0 1 81 = 43921576577959 := by decide +kernel
private theorem trial31_82 : total 82 (slab 80 2000 1333 3 0 1) = 744907245053738 :=
  total_step trial31_81 trial31slab81

private theorem trial31slab82 : slab 80 2000 1333 3 0 1 82 = 5686512532731 := by decide +kernel
private theorem trial31_83 : total 83 (slab 80 2000 1333 3 0 1) = 750593757586469 :=
  total_step trial31_82 trial31slab82

private theorem trial31slab83 : slab 80 2000 1333 3 0 1 83 = 1384195898979 := by decide +kernel
private theorem trial31_84 : total 84 (slab 80 2000 1333 3 0 1) = 751977953485448 :=
  total_step trial31_83 trial31slab83

private theorem trial31slab84 : slab 80 2000 1333 3 0 1 84 = 485020295677 := by decide +kernel
private theorem trial31_85 : total 85 (slab 80 2000 1333 3 0 1) = 752462973781125 :=
  total_step trial31_84 trial31slab84

private theorem trial31slab85 : slab 80 2000 1333 3 0 1 85 = 211382744369 := by decide +kernel
private theorem trial31_86 : total 86 (slab 80 2000 1333 3 0 1) = 752674356525494 :=
  total_step trial31_85 trial31slab85

private theorem trial31slab86 : slab 80 2000 1333 3 0 1 86 = 106300161638 := by decide +kernel
private theorem trial31_87 : total 87 (slab 80 2000 1333 3 0 1) = 752780656687132 :=
  total_step trial31_86 trial31slab86

private theorem trial31slab87 : slab 80 2000 1333 3 0 1 87 = 59136346688 := by decide +kernel
private theorem trial31_88 : total 88 (slab 80 2000 1333 3 0 1) = 752839793033820 :=
  total_step trial31_87 trial31slab87

private theorem trial31slab88 : slab 80 2000 1333 3 0 1 88 = 35463404214 := by decide +kernel
private theorem trial31_89 : total 89 (slab 80 2000 1333 3 0 1) = 752875256438034 :=
  total_step trial31_88 trial31slab88

private theorem trial31slab89 : slab 80 2000 1333 3 0 1 89 = 22537278924 := by decide +kernel
private theorem trial31_90 : total 90 (slab 80 2000 1333 3 0 1) = 752897793716958 :=
  total_step trial31_89 trial31slab89

private theorem trial31slab90 : slab 80 2000 1333 3 0 1 90 = 14999519419 := by decide +kernel
private theorem trial31_91 : total 91 (slab 80 2000 1333 3 0 1) = 752912793236377 :=
  total_step trial31_90 trial31slab90

private theorem trial31slab91 : slab 80 2000 1333 3 0 1 91 = 10365630086 := by decide +kernel
private theorem trial31_92 : total 92 (slab 80 2000 1333 3 0 1) = 752923158866463 :=
  total_step trial31_91 trial31slab91

private theorem trial31slab92 : slab 80 2000 1333 3 0 1 92 = 7390737631 := by decide +kernel
private theorem trial31_93 : total 93 (slab 80 2000 1333 3 0 1) = 752930549604094 :=
  total_step trial31_92 trial31slab92

private theorem trial31slab93 : slab 80 2000 1333 3 0 1 93 = 5410449272 := by decide +kernel
private theorem trial31_94 : total 94 (slab 80 2000 1333 3 0 1) = 752935960053366 :=
  total_step trial31_93 trial31slab93

private theorem trial31slab94 : slab 80 2000 1333 3 0 1 94 = 4051095779 := by decide +kernel
private theorem trial31_95 : total 95 (slab 80 2000 1333 3 0 1) = 752940011149145 :=
  total_step trial31_94 trial31slab94

private theorem trial31slab95 : slab 80 2000 1333 3 0 1 95 = 3093011905 := by decide +kernel
private theorem trial31_96 : total 96 (slab 80 2000 1333 3 0 1) = 752943104161050 :=
  total_step trial31_95 trial31slab95

private theorem trial31slab96 : slab 80 2000 1333 3 0 1 96 = 2402081486 := by decide +kernel
private theorem trial31_97 : total 97 (slab 80 2000 1333 3 0 1) = 752945506242536 :=
  total_step trial31_96 trial31slab96

private theorem trial31slab97 : slab 80 2000 1333 3 0 1 97 = 1893691625 := by decide +kernel
private theorem trial31_98 : total 98 (slab 80 2000 1333 3 0 1) = 752947399934161 :=
  total_step trial31_97 trial31slab97

private theorem trial31slab98 : slab 80 2000 1333 3 0 1 98 = 1512909077 := by decide +kernel
private theorem trial31_99 : total 99 (slab 80 2000 1333 3 0 1) = 752948912843238 :=
  total_step trial31_98 trial31slab98

private theorem trial31slab99 : slab 80 2000 1333 3 0 1 99 = 1223154971 := by decide +kernel
private theorem trial31_100 : total 100 (slab 80 2000 1333 3 0 1) = 752950135998209 :=
  total_step trial31_99 trial31slab99

private theorem trial31slab100 : slab 80 2000 1333 3 0 1 100 = 999520685 := by decide +kernel
private theorem trial31_101 : total 101 (slab 80 2000 1333 3 0 1) = 752951135518894 :=
  total_step trial31_100 trial31slab100

private theorem trial31slab101 : slab 80 2000 1333 3 0 1 101 = 824698875 := by decide +kernel
private theorem trial31_102 : total 102 (slab 80 2000 1333 3 0 1) = 752951960217769 :=
  total_step trial31_101 trial31slab101

private theorem trial31slab102 : slab 80 2000 1333 3 0 1 102 = 686443907 := by decide +kernel
private theorem trial31_103 : total 103 (slab 80 2000 1333 3 0 1) = 752952646661676 :=
  total_step trial31_102 trial31slab102

private theorem trial31slab103 : slab 80 2000 1333 3 0 1 103 = 575949289 := by decide +kernel
private theorem trial31_104 : total 104 (slab 80 2000 1333 3 0 1) = 752953222610965 :=
  total_step trial31_103 trial31slab103

private theorem trial31slab104 : slab 80 2000 1333 3 0 1 104 = 486786826 := by decide +kernel
private theorem trial31_105 : total 105 (slab 80 2000 1333 3 0 1) = 752953709397791 :=
  total_step trial31_104 trial31slab104

private theorem trial31slab105 : slab 80 2000 1333 3 0 1 105 = 414199855 := by decide +kernel
private theorem trial31_106 : total 106 (slab 80 2000 1333 3 0 1) = 752954123597646 :=
  total_step trial31_105 trial31slab105

private theorem trial31slab106 : slab 80 2000 1333 3 0 1 106 = 354623864 := by decide +kernel
private theorem trial31_107 : total 107 (slab 80 2000 1333 3 0 1) = 752954478221510 :=
  total_step trial31_106 trial31slab106

private theorem trial31slab107 : slab 80 2000 1333 3 0 1 107 = 305358017 := by decide +kernel
private theorem trial31_108 : total 108 (slab 80 2000 1333 3 0 1) = 752954783579527 :=
  total_step trial31_107 trial31slab107

private theorem trial31slab108 : slab 80 2000 1333 3 0 1 108 = 264333409 := by decide +kernel
private theorem trial31_109 : total 109 (slab 80 2000 1333 3 0 1) = 752955047912936 :=
  total_step trial31_108 trial31slab108

private theorem trial31slab109 : slab 80 2000 1333 3 0 1 109 = 229949437 := by decide +kernel
private theorem trial31_110 : total 110 (slab 80 2000 1333 3 0 1) = 752955277862373 :=
  total_step trial31_109 trial31slab109

private theorem trial31slab110 : slab 80 2000 1333 3 0 1 110 = 200957129 := by decide +kernel
private theorem trial31_111 : total 111 (slab 80 2000 1333 3 0 1) = 752955478819502 :=
  total_step trial31_110 trial31slab110

private theorem trial31slab111 : slab 80 2000 1333 3 0 1 111 = 176373020 := by decide +kernel
private theorem trial31_112 : total 112 (slab 80 2000 1333 3 0 1) = 752955655192522 :=
  total_step trial31_111 trial31slab111

private theorem trial31slab112 : slab 80 2000 1333 3 0 1 112 = 155416428 := by decide +kernel
private theorem trial31_113 : total 113 (slab 80 2000 1333 3 0 1) = 752955810608950 :=
  total_step trial31_112 trial31slab112

private theorem trial31slab113 : slab 80 2000 1333 3 0 1 113 = 137463993 := by decide +kernel
private theorem trial31_114 : total 114 (slab 80 2000 1333 3 0 1) = 752955948072943 :=
  total_step trial31_113 trial31slab113

private theorem trial31slab114 : slab 80 2000 1333 3 0 1 114 = 122013407 := by decide +kernel
private theorem trial31_115 : total 115 (slab 80 2000 1333 3 0 1) = 752956070086350 :=
  total_step trial31_114 trial31slab114

private theorem trial31slab115 : slab 80 2000 1333 3 0 1 115 = 108657414 := by decide +kernel
private theorem trial31_116 : total 116 (slab 80 2000 1333 3 0 1) = 752956178743764 :=
  total_step trial31_115 trial31slab115

private theorem trial31slab116 : slab 80 2000 1333 3 0 1 116 = 97064884 := by decide +kernel
private theorem trial31_117 : total 117 (slab 80 2000 1333 3 0 1) = 752956275808648 :=
  total_step trial31_116 trial31slab116

private theorem trial31slab117 : slab 80 2000 1333 3 0 1 117 = 86963403 := by decide +kernel
private theorem trial31_118 : total 118 (slab 80 2000 1333 3 0 1) = 752956362772051 :=
  total_step trial31_117 trial31slab117

private theorem trial31slab118 : slab 80 2000 1333 3 0 1 118 = 78129193 := by decide +kernel
private theorem trial31_119 : total 119 (slab 80 2000 1333 3 0 1) = 752956440901244 :=
  total_step trial31_118 trial31slab118

private theorem trial31slab119 : slab 80 2000 1333 3 0 1 119 = 70375501 := by decide +kernel
private theorem trial31_120 : total 120 (slab 80 2000 1333 3 0 1) = 752956511276745 :=
  total_step trial31_119 trial31slab119

private theorem trial31slab120 : slab 80 2000 1333 3 0 1 120 = 63548182 := by decide +kernel
private theorem trial31_121 : total 121 (slab 80 2000 1333 3 0 1) = 752956574824927 :=
  total_step trial31_120 trial31slab120

private theorem trial31slab121 : slab 80 2000 1333 3 0 1 121 = 57517701 := by decide +kernel
private theorem trial31_122 : total 122 (slab 80 2000 1333 3 0 1) = 752956632342628 :=
  total_step trial31_121 trial31slab121

private theorem trial31slab122 : slab 80 2000 1333 3 0 1 122 = 52175122 := by decide +kernel
private theorem trial31_123 : total 123 (slab 80 2000 1333 3 0 1) = 752956684517750 :=
  total_step trial31_122 trial31slab122

private theorem trial31slab123 : slab 80 2000 1333 3 0 1 123 = 47428067 := by decide +kernel
private theorem trial31_124 : total 124 (slab 80 2000 1333 3 0 1) = 752956731945817 :=
  total_step trial31_123 trial31slab123

private theorem trial31slab124 : slab 80 2000 1333 3 0 1 124 = 43199438 := by decide +kernel
private theorem trial31_125 : total 125 (slab 80 2000 1333 3 0 1) = 752956775145255 :=
  total_step trial31_124 trial31slab124

private theorem trial31slab125 : slab 80 2000 1333 3 0 1 125 = 39422536 := by decide +kernel
private theorem trial31_126 : total 126 (slab 80 2000 1333 3 0 1) = 752956814567791 :=
  total_step trial31_125 trial31slab125

private theorem trial31slab126 : slab 80 2000 1333 3 0 1 126 = 36040854 := by decide +kernel
private theorem trial31_127 : total 127 (slab 80 2000 1333 3 0 1) = 752956850608645 :=
  total_step trial31_126 trial31slab126

private theorem trial31slab127 : slab 80 2000 1333 3 0 1 127 = 33005896 := by decide +kernel
private theorem trial31_128 : total 128 (slab 80 2000 1333 3 0 1) = 752956883614541 :=
  total_step trial31_127 trial31slab127

private theorem trial31slab128 : slab 80 2000 1333 3 0 1 128 = 30276353 := by decide +kernel
private theorem trial31_129 : total 129 (slab 80 2000 1333 3 0 1) = 752956913890894 :=
  total_step trial31_128 trial31slab128

private theorem trial31slab129 : slab 80 2000 1333 3 0 1 129 = 27815646 := by decide +kernel
private theorem trial31_130 : total 130 (slab 80 2000 1333 3 0 1) = 752956941706540 :=
  total_step trial31_129 trial31slab129

private theorem trial31slab130 : slab 80 2000 1333 3 0 1 130 = 25593172 := by decide +kernel
private theorem trial31_131 : total 131 (slab 80 2000 1333 3 0 1) = 752956967299712 :=
  total_step trial31_130 trial31slab130

private theorem trial31slab131 : slab 80 2000 1333 3 0 1 131 = 23581789 := by decide +kernel
private theorem trial31_132 : total 132 (slab 80 2000 1333 3 0 1) = 752956990881501 :=
  total_step trial31_131 trial31slab131

private theorem trial31slab132 : slab 80 2000 1333 3 0 1 132 = 21758075 := by decide +kernel
private theorem trial31_133 : total 133 (slab 80 2000 1333 3 0 1) = 752957012639576 :=
  total_step trial31_132 trial31slab132

private theorem trial31slab133 : slab 80 2000 1333 3 0 1 133 = 20101618 := by decide +kernel
private theorem trial31_134 : total 134 (slab 80 2000 1333 3 0 1) = 752957032741194 :=
  total_step trial31_133 trial31slab133

private theorem trial31slab134 : slab 80 2000 1333 3 0 1 134 = 18594384 := by decide +kernel
private theorem trial31_135 : total 135 (slab 80 2000 1333 3 0 1) = 752957051335578 :=
  total_step trial31_134 trial31slab134

private theorem trial31slab135 : slab 80 2000 1333 3 0 1 135 = 17220569 := by decide +kernel
private theorem trial31_136 : total 136 (slab 80 2000 1333 3 0 1) = 752957068556147 :=
  total_step trial31_135 trial31slab135

private theorem trial31slab136 : slab 80 2000 1333 3 0 1 136 = 15966833 := by decide +kernel
private theorem trial31_137 : total 137 (slab 80 2000 1333 3 0 1) = 752957084522980 :=
  total_step trial31_136 trial31slab136

private theorem trial31slab137 : slab 80 2000 1333 3 0 1 137 = 14820363 := by decide +kernel
private theorem trial31_138 : total 138 (slab 80 2000 1333 3 0 1) = 752957099343343 :=
  total_step trial31_137 trial31slab137

private theorem trial31slab138 : slab 80 2000 1333 3 0 1 138 = 13770872 := by decide +kernel
private theorem trial31_139 : total 139 (slab 80 2000 1333 3 0 1) = 752957113114215 :=
  total_step trial31_138 trial31slab138

private theorem trial31slab139 : slab 80 2000 1333 3 0 1 139 = 12808496 := by decide +kernel
private theorem trial31_140 : total 140 (slab 80 2000 1333 3 0 1) = 752957125922711 :=
  total_step trial31_139 trial31slab139

private theorem trial31slab140 : slab 80 2000 1333 3 0 1 140 = 11925136 := by decide +kernel
private theorem trial31_141 : total 141 (slab 80 2000 1333 3 0 1) = 752957137847847 :=
  total_step trial31_140 trial31slab140

private theorem trial31slab141 : slab 80 2000 1333 3 0 1 141 = 11112843 := by decide +kernel
private theorem trial31_142 : total 142 (slab 80 2000 1333 3 0 1) = 752957148960690 :=
  total_step trial31_141 trial31slab141

private theorem trial31slab142 : slab 80 2000 1333 3 0 1 142 = 10365542 := by decide +kernel
private theorem trial31_143 : total 143 (slab 80 2000 1333 3 0 1) = 752957159326232 :=
  total_step trial31_142 trial31slab142

private theorem trial31slab143 : slab 80 2000 1333 3 0 1 143 = 9676627 := by decide +kernel
private theorem trial31_144 : total 144 (slab 80 2000 1333 3 0 1) = 752957169002859 :=
  total_step trial31_143 trial31slab143

private theorem trial31slab144 : slab 80 2000 1333 3 0 1 144 = 9041314 := by decide +kernel
private theorem trial31_145 : total 145 (slab 80 2000 1333 3 0 1) = 752957178044173 :=
  total_step trial31_144 trial31slab144

private theorem trial31slab145 : slab 80 2000 1333 3 0 1 145 = 8454491 := by decide +kernel
private theorem trial31_146 : total 146 (slab 80 2000 1333 3 0 1) = 752957186498664 :=
  total_step trial31_145 trial31slab145

private theorem trial31slab146 : slab 80 2000 1333 3 0 1 146 = 7911906 := by decide +kernel
private theorem trial31_147 : total 147 (slab 80 2000 1333 3 0 1) = 752957194410570 :=
  total_step trial31_146 trial31slab146

private theorem trial31slab147 : slab 80 2000 1333 3 0 1 147 = 7409480 := by decide +kernel
private theorem trial31_148 : total 148 (slab 80 2000 1333 3 0 1) = 752957201820050 :=
  total_step trial31_147 trial31slab147

private theorem trial31slab148 : slab 80 2000 1333 3 0 1 148 = 6944286 := by decide +kernel
private theorem trial31_149 : total 149 (slab 80 2000 1333 3 0 1) = 752957208764336 :=
  total_step trial31_148 trial31slab148

private theorem trial31slab149 : slab 80 2000 1333 3 0 1 149 = 6512852 := by decide +kernel
private theorem trial31_150 : total 150 (slab 80 2000 1333 3 0 1) = 752957215277188 :=
  total_step trial31_149 trial31slab149

private theorem trial31slab150 : slab 80 2000 1333 3 0 1 150 = 6112325 := by decide +kernel
private theorem trial31_151 : total 151 (slab 80 2000 1333 3 0 1) = 752957221389513 :=
  total_step trial31_150 trial31slab150

private theorem trial31slab151 : slab 80 2000 1333 3 0 1 151 = 5740295 := by decide +kernel
private theorem trial31_152 : total 152 (slab 80 2000 1333 3 0 1) = 752957227129808 :=
  total_step trial31_151 trial31slab151

private theorem trial31slab152 : slab 80 2000 1333 3 0 1 152 = 5394680 := by decide +kernel
private theorem trial31_153 : total 153 (slab 80 2000 1333 3 0 1) = 752957232524488 :=
  total_step trial31_152 trial31slab152

private theorem trial31slab153 : slab 80 2000 1333 3 0 1 153 = 5072625 := by decide +kernel
private theorem trial31_154 : total 154 (slab 80 2000 1333 3 0 1) = 752957237597113 :=
  total_step trial31_153 trial31slab153

private theorem trial31slab154 : slab 80 2000 1333 3 0 1 154 = 4772664 := by decide +kernel
private theorem trial31_155 : total 155 (slab 80 2000 1333 3 0 1) = 752957242369777 :=
  total_step trial31_154 trial31slab154

private theorem trial31slab155 : slab 80 2000 1333 3 0 1 155 = 4493219 := by decide +kernel
private theorem trial31_156 : total 156 (slab 80 2000 1333 3 0 1) = 752957246862996 :=
  total_step trial31_155 trial31slab155

private theorem trial31slab156 : slab 80 2000 1333 3 0 1 156 = 4232853 := by decide +kernel
private theorem trial31_157 : total 157 (slab 80 2000 1333 3 0 1) = 752957251095849 :=
  total_step trial31_156 trial31slab156

private theorem trial31slab157 : slab 80 2000 1333 3 0 1 157 = 3989498 := by decide +kernel
private theorem trial31_158 : total 158 (slab 80 2000 1333 3 0 1) = 752957255085347 :=
  total_step trial31_157 trial31slab157

private theorem trial31slab158 : slab 80 2000 1333 3 0 1 158 = 3762200 := by decide +kernel
private theorem trial31_159 : total 159 (slab 80 2000 1333 3 0 1) = 752957258847547 :=
  total_step trial31_158 trial31slab158

private theorem trial31slab159 : slab 80 2000 1333 3 0 1 159 = 3549665 := by decide +kernel
private theorem trial31_160 : total 160 (slab 80 2000 1333 3 0 1) = 752957262397212 :=
  total_step trial31_159 trial31slab159

private theorem trial31slab160 : slab 80 2000 1333 3 0 1 160 = 3351058 := by decide +kernel
private theorem trial31_161 : total 161 (slab 80 2000 1333 3 0 1) = 752957265748270 :=
  total_step trial31_160 trial31slab160

theorem trial31 : part 80 2000 1333 3 0 1 = 752957265748270 := trial31_161

end LJ.Exact
