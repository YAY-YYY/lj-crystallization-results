import LJ.Step
import LJ.FineCode

namespace LJ.Ewald.Code
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fine3101_0 : Exact.total 0 (slab 34 3 1 false 1) = 0 := rfl

private theorem fine3101s0 : slab 34 3 1 false 1 0 = 0 := by decide +kernel
private theorem fine3101_1 : Exact.total 1 (slab 34 3 1 false 1) = 0 :=
  Exact.total_step fine3101_0 fine3101s0

private theorem fine3101s1 : slab 34 3 1 false 1 1 = 0 := by decide +kernel
private theorem fine3101_2 : Exact.total 2 (slab 34 3 1 false 1) = 0 :=
  Exact.total_step fine3101_1 fine3101s1

private theorem fine3101s2 : slab 34 3 1 false 1 2 = 0 := by decide +kernel
private theorem fine3101_3 : Exact.total 3 (slab 34 3 1 false 1) = 0 :=
  Exact.total_step fine3101_2 fine3101s2

private theorem fine3101s3 : slab 34 3 1 false 1 3 = 0 := by decide +kernel
private theorem fine3101_4 : Exact.total 4 (slab 34 3 1 false 1) = 0 :=
  Exact.total_step fine3101_3 fine3101s3

private theorem fine3101s4 : slab 34 3 1 false 1 4 = 0 := by decide +kernel
private theorem fine3101_5 : Exact.total 5 (slab 34 3 1 false 1) = 0 :=
  Exact.total_step fine3101_4 fine3101s4

private theorem fine3101s5 : slab 34 3 1 false 1 5 = 0 := by decide +kernel
private theorem fine3101_6 : Exact.total 6 (slab 34 3 1 false 1) = 0 :=
  Exact.total_step fine3101_5 fine3101s5

private theorem fine3101s6 : slab 34 3 1 false 1 6 = 0 := by decide +kernel
private theorem fine3101_7 : Exact.total 7 (slab 34 3 1 false 1) = 0 :=
  Exact.total_step fine3101_6 fine3101s6

private theorem fine3101s7 : slab 34 3 1 false 1 7 = 40 := by decide +kernel
private theorem fine3101_8 : Exact.total 8 (slab 34 3 1 false 1) = 40 :=
  Exact.total_step fine3101_7 fine3101s7

private theorem fine3101s8 : slab 34 3 1 false 1 8 = 1116 := by decide +kernel
private theorem fine3101_9 : Exact.total 9 (slab 34 3 1 false 1) = 1156 :=
  Exact.total_step fine3101_8 fine3101s8

private theorem fine3101s9 : slab 34 3 1 false 1 9 = 13854 := by decide +kernel
private theorem fine3101_10 : Exact.total 10 (slab 34 3 1 false 1) = 15010 :=
  Exact.total_step fine3101_9 fine3101s9

private theorem fine3101s10 : slab 34 3 1 false 1 10 = 146896 := by decide +kernel
private theorem fine3101_11 : Exact.total 11 (slab 34 3 1 false 1) = 161906 :=
  Exact.total_step fine3101_10 fine3101s10

private theorem fine3101s11 : slab 34 3 1 false 1 11 = 1411370 := by decide +kernel
private theorem fine3101_12 : Exact.total 12 (slab 34 3 1 false 1) = 1573276 :=
  Exact.total_step fine3101_11 fine3101s11

private theorem fine3101s12 : slab 34 3 1 false 1 12 = 12389252 := by decide +kernel
private theorem fine3101_13 : Exact.total 13 (slab 34 3 1 false 1) = 13962528 :=
  Exact.total_step fine3101_12 fine3101s12

private theorem fine3101s13 : slab 34 3 1 false 1 13 = 99486902 := by decide +kernel
private theorem fine3101_14 : Exact.total 14 (slab 34 3 1 false 1) = 113449430 :=
  Exact.total_step fine3101_13 fine3101s13

private theorem fine3101s14 : slab 34 3 1 false 1 14 = 731279592 := by decide +kernel
private theorem fine3101_15 : Exact.total 15 (slab 34 3 1 false 1) = 844729022 :=
  Exact.total_step fine3101_14 fine3101s14

private theorem fine3101s15 : slab 34 3 1 false 1 15 = 4923510042 := by decide +kernel
private theorem fine3101_16 : Exact.total 16 (slab 34 3 1 false 1) = 5768239064 :=
  Exact.total_step fine3101_15 fine3101s15

private theorem fine3101s16 : slab 34 3 1 false 1 16 = 30385329544 := by decide +kernel
private theorem fine3101_17 : Exact.total 17 (slab 34 3 1 false 1) = 36153568608 :=
  Exact.total_step fine3101_16 fine3101s16

private theorem fine3101s17 : slab 34 3 1 false 1 17 = 172043852098 := by decide +kernel
private theorem fine3101_18 : Exact.total 18 (slab 34 3 1 false 1) = 208197420706 :=
  Exact.total_step fine3101_17 fine3101s17

private theorem fine3101s18 : slab 34 3 1 false 1 18 = 894689669872 := by decide +kernel
private theorem fine3101_19 : Exact.total 19 (slab 34 3 1 false 1) = 1102887090578 :=
  Exact.total_step fine3101_18 fine3101s18

private theorem fine3101s19 : slab 34 3 1 false 1 19 = 4279027513678 := by decide +kernel
private theorem fine3101_20 : Exact.total 20 (slab 34 3 1 false 1) = 5381914604256 :=
  Exact.total_step fine3101_19 fine3101s19

private theorem fine3101s20 : slab 34 3 1 false 1 20 = 18853147729788 := by decide +kernel
private theorem fine3101_21 : Exact.total 21 (slab 34 3 1 false 1) = 24235062334044 :=
  Exact.total_step fine3101_20 fine3101s20

private theorem fine3101s21 : slab 34 3 1 false 1 21 = 76685399439230 := by decide +kernel
private theorem fine3101_22 : Exact.total 22 (slab 34 3 1 false 1) = 100920461773274 :=
  Exact.total_step fine3101_21 fine3101s21

private theorem fine3101s22 : slab 34 3 1 false 1 22 = 288754384579504 := by decide +kernel
private theorem fine3101_23 : Exact.total 23 (slab 34 3 1 false 1) = 389674846352778 :=
  Exact.total_step fine3101_22 fine3101s22

private theorem fine3101s23 : slab 34 3 1 false 1 23 = 1010221511499988 := by decide +kernel
private theorem fine3101_24 : Exact.total 24 (slab 34 3 1 false 1) = 1399896357852766 :=
  Exact.total_step fine3101_23 fine3101s23

private theorem fine3101s24 : slab 34 3 1 false 1 24 = 3300108424872236 := by decide +kernel
private theorem fine3101_25 : Exact.total 25 (slab 34 3 1 false 1) = 4700004782725002 :=
  Exact.total_step fine3101_24 fine3101s24

private theorem fine3101s25 : slab 34 3 1 false 1 25 = 10136033499248694 := by decide +kernel
private theorem fine3101_26 : Exact.total 26 (slab 34 3 1 false 1) = 14836038281973696 :=
  Exact.total_step fine3101_25 fine3101s25

private theorem fine3101s26 : slab 34 3 1 false 1 26 = 29564626090638180 := by decide +kernel
private theorem fine3101_27 : Exact.total 27 (slab 34 3 1 false 1) = 44400664372611876 :=
  Exact.total_step fine3101_26 fine3101s26

private theorem fine3101s27 : slab 34 3 1 false 1 27 = 83127066925817802 := by decide +kernel
private theorem fine3101_28 : Exact.total 28 (slab 34 3 1 false 1) = 127527731298429678 :=
  Exact.total_step fine3101_27 fine3101s27

private theorem fine3101s28 : slab 34 3 1 false 1 28 = 230661478291214836 := by decide +kernel
private theorem fine3101_29 : Exact.total 29 (slab 34 3 1 false 1) = 358189209589644514 :=
  Exact.total_step fine3101_28 fine3101s28

private theorem fine3101s29 : slab 34 3 1 false 1 29 = 656775483940974754 := by decide +kernel
private theorem fine3101_30 : Exact.total 30 (slab 34 3 1 false 1) = 1014964693530619268 :=
  Exact.total_step fine3101_29 fine3101s29

private theorem fine3101s30 : slab 34 3 1 false 1 30 = 2061126401233040836 := by decide +kernel
private theorem fine3101_31 : Exact.total 31 (slab 34 3 1 false 1) = 3076091094763660104 :=
  Exact.total_step fine3101_30 fine3101s30

private theorem fine3101s31 : slab 34 3 1 false 1 31 = 8392291085962446598 := by decide +kernel
private theorem fine3101_32 : Exact.total 32 (slab 34 3 1 false 1) = 11468382180726106702 :=
  Exact.total_step fine3101_31 fine3101s31

private theorem fine3101s32 : slab 34 3 1 false 1 32 = 70172220571802367452 := by decide +kernel
private theorem fine3101_33 : Exact.total 33 (slab 34 3 1 false 1) = 81640602752528474154 :=
  Exact.total_step fine3101_32 fine3101s32

private theorem fine3101s33 : slab 34 3 1 false 1 33 = 2288787258216941336046 := by decide +kernel
private theorem fine3101_34 : Exact.total 34 (slab 34 3 1 false 1) = 2370427860969469810200 :=
  Exact.total_step fine3101_33 fine3101s33

private theorem fine3101s34 : slab 34 3 1 false 1 34 = 4088884738265931552656 := by decide +kernel
private theorem fine3101_35 : Exact.total 35 (slab 34 3 1 false 1) = 6459312599235401362856 :=
  Exact.total_step fine3101_34 fine3101s34

private theorem fine3101s35 : slab 34 3 1 false 1 35 = 196593115168926884822 := by decide +kernel
private theorem fine3101_36 : Exact.total 36 (slab 34 3 1 false 1) = 6655905714404328247678 :=
  Exact.total_step fine3101_35 fine3101s35

private theorem fine3101s36 : slab 34 3 1 false 1 36 = 15156488589292088104 := by decide +kernel
private theorem fine3101_37 : Exact.total 37 (slab 34 3 1 false 1) = 6671062202993620335782 :=
  Exact.total_step fine3101_36 fine3101s36

private theorem fine3101s37 : slab 34 3 1 false 1 37 = 3154545167304141196 := by decide +kernel
private theorem fine3101_38 : Exact.total 38 (slab 34 3 1 false 1) = 6674216748160924476978 :=
  Exact.total_step fine3101_37 fine3101s37

private theorem fine3101s38 : slab 34 3 1 false 1 38 = 946377563712030328 := by decide +kernel
private theorem fine3101_39 : Exact.total 39 (slab 34 3 1 false 1) = 6675163125724636507306 :=
  Exact.total_step fine3101_38 fine3101s38

private theorem fine3101s39 : slab 34 3 1 false 1 39 = 325147580870873608 := by decide +kernel
private theorem fine3101_40 : Exact.total 40 (slab 34 3 1 false 1) = 6675488273305507380914 :=
  Exact.total_step fine3101_39 fine3101s39

private theorem fine3101s40 : slab 34 3 1 false 1 40 = 116806895016299976 := by decide +kernel
private theorem fine3101_41 : Exact.total 41 (slab 34 3 1 false 1) = 6675605080200523680890 :=
  Exact.total_step fine3101_40 fine3101s40

private theorem fine3101s41 : slab 34 3 1 false 1 41 = 41859331424538466 := by decide +kernel
private theorem fine3101_42 : Exact.total 42 (slab 34 3 1 false 1) = 6675646939531948219356 :=
  Exact.total_step fine3101_41 fine3101s41

private theorem fine3101s42 : slab 34 3 1 false 1 42 = 14556709121598500 := by decide +kernel
private theorem fine3101_43 : Exact.total 43 (slab 34 3 1 false 1) = 6675661496241069817856 :=
  Exact.total_step fine3101_42 fine3101s42

private theorem fine3101s43 : slab 34 3 1 false 1 43 = 4828016504819792 := by decide +kernel
private theorem fine3101_44 : Exact.total 44 (slab 34 3 1 false 1) = 6675666324257574637648 :=
  Exact.total_step fine3101_43 fine3101s43

private theorem fine3101s44 : slab 34 3 1 false 1 44 = 1509970140683268 := by decide +kernel
private theorem fine3101_45 : Exact.total 45 (slab 34 3 1 false 1) = 6675667834227715320916 :=
  Exact.total_step fine3101_44 fine3101s44

private theorem fine3101s45 : slab 34 3 1 false 1 45 = 441854943328686 := by decide +kernel
private theorem fine3101_46 : Exact.total 46 (slab 34 3 1 false 1) = 6675668276082658649602 :=
  Exact.total_step fine3101_45 fine3101s45

private theorem fine3101s46 : slab 34 3 1 false 1 46 = 120311200406260 := by decide +kernel
private theorem fine3101_47 : Exact.total 47 (slab 34 3 1 false 1) = 6675668396393859055862 :=
  Exact.total_step fine3101_46 fine3101s46

private theorem fine3101s47 : slab 34 3 1 false 1 47 = 30359704817382 := by decide +kernel
private theorem fine3101_48 : Exact.total 48 (slab 34 3 1 false 1) = 6675668426753563873244 :=
  Exact.total_step fine3101_47 fine3101s47

private theorem fine3101s48 : slab 34 3 1 false 1 48 = 7078529246912 := by decide +kernel
private theorem fine3101_49 : Exact.total 49 (slab 34 3 1 false 1) = 6675668433832093120156 :=
  Exact.total_step fine3101_48 fine3101s48

private theorem fine3101s49 : slab 34 3 1 false 1 49 = 1521379507580 := by decide +kernel
private theorem fine3101_50 : Exact.total 50 (slab 34 3 1 false 1) = 6675668435353472627736 :=
  Exact.total_step fine3101_49 fine3101s49

private theorem fine3101s50 : slab 34 3 1 false 1 50 = 300881447016 := by decide +kernel
private theorem fine3101_51 : Exact.total 51 (slab 34 3 1 false 1) = 6675668435654354074752 :=
  Exact.total_step fine3101_50 fine3101s50

private theorem fine3101s51 : slab 34 3 1 false 1 51 = 54675330062 := by decide +kernel
private theorem fine3101_52 : Exact.total 52 (slab 34 3 1 false 1) = 6675668435709029404814 :=
  Exact.total_step fine3101_51 fine3101s51

private theorem fine3101s52 : slab 34 3 1 false 1 52 = 9118437688 := by decide +kernel
private theorem fine3101_53 : Exact.total 53 (slab 34 3 1 false 1) = 6675668435718147842502 :=
  Exact.total_step fine3101_52 fine3101s52

private theorem fine3101s53 : slab 34 3 1 false 1 53 = 1394339818 := by decide +kernel
private theorem fine3101_54 : Exact.total 54 (slab 34 3 1 false 1) = 6675668435719542182320 :=
  Exact.total_step fine3101_53 fine3101s53

private theorem fine3101s54 : slab 34 3 1 false 1 54 = 195340584 := by decide +kernel
private theorem fine3101_55 : Exact.total 55 (slab 34 3 1 false 1) = 6675668435719737522904 :=
  Exact.total_step fine3101_54 fine3101s54

private theorem fine3101s55 : slab 34 3 1 false 1 55 = 25055422 := by decide +kernel
private theorem fine3101_56 : Exact.total 56 (slab 34 3 1 false 1) = 6675668435719762578326 :=
  Exact.total_step fine3101_55 fine3101s55

private theorem fine3101s56 : slab 34 3 1 false 1 56 = 2940556 := by decide +kernel
private theorem fine3101_57 : Exact.total 57 (slab 34 3 1 false 1) = 6675668435719765518882 :=
  Exact.total_step fine3101_56 fine3101s56

private theorem fine3101s57 : slab 34 3 1 false 1 57 = 315482 := by decide +kernel
private theorem fine3101_58 : Exact.total 58 (slab 34 3 1 false 1) = 6675668435719765834364 :=
  Exact.total_step fine3101_57 fine3101s57

private theorem fine3101s58 : slab 34 3 1 false 1 58 = 30820 := by decide +kernel
private theorem fine3101_59 : Exact.total 59 (slab 34 3 1 false 1) = 6675668435719765865184 :=
  Exact.total_step fine3101_58 fine3101s58

private theorem fine3101s59 : slab 34 3 1 false 1 59 = 2650 := by decide +kernel
private theorem fine3101_60 : Exact.total 60 (slab 34 3 1 false 1) = 6675668435719765867834 :=
  Exact.total_step fine3101_59 fine3101s59

private theorem fine3101s60 : slab 34 3 1 false 1 60 = 152 := by decide +kernel
private theorem fine3101_61 : Exact.total 61 (slab 34 3 1 false 1) = 6675668435719765867986 :=
  Exact.total_step fine3101_60 fine3101s60

private theorem fine3101s61 : slab 34 3 1 false 1 61 = 0 := by decide +kernel
private theorem fine3101_62 : Exact.total 62 (slab 34 3 1 false 1) = 6675668435719765867986 :=
  Exact.total_step fine3101_61 fine3101s61

private theorem fine3101s62 : slab 34 3 1 false 1 62 = 0 := by decide +kernel
private theorem fine3101_63 : Exact.total 63 (slab 34 3 1 false 1) = 6675668435719765867986 :=
  Exact.total_step fine3101_62 fine3101s62

private theorem fine3101s63 : slab 34 3 1 false 1 63 = 0 := by decide +kernel
private theorem fine3101_64 : Exact.total 64 (slab 34 3 1 false 1) = 6675668435719765867986 :=
  Exact.total_step fine3101_63 fine3101s63

private theorem fine3101s64 : slab 34 3 1 false 1 64 = 0 := by decide +kernel
private theorem fine3101_65 : Exact.total 65 (slab 34 3 1 false 1) = 6675668435719765867986 :=
  Exact.total_step fine3101_64 fine3101s64

private theorem fine3101s65 : slab 34 3 1 false 1 65 = 0 := by decide +kernel
private theorem fine3101_66 : Exact.total 66 (slab 34 3 1 false 1) = 6675668435719765867986 :=
  Exact.total_step fine3101_65 fine3101s65

private theorem fine3101s66 : slab 34 3 1 false 1 66 = 0 := by decide +kernel
private theorem fine3101_67 : Exact.total 67 (slab 34 3 1 false 1) = 6675668435719765867986 :=
  Exact.total_step fine3101_66 fine3101s66

private theorem fine3101s67 : slab 34 3 1 false 1 67 = 0 := by decide +kernel
private theorem fine3101_68 : Exact.total 68 (slab 34 3 1 false 1) = 6675668435719765867986 :=
  Exact.total_step fine3101_67 fine3101s67

private theorem fine3101s68 : slab 34 3 1 false 1 68 = 0 := by decide +kernel
private theorem fine3101_69 : Exact.total 69 (slab 34 3 1 false 1) = 6675668435719765867986 :=
  Exact.total_step fine3101_68 fine3101s68

theorem fine3101 : part 34 3 1 false 1 = 6675668435719765867986 := fine3101_69

end LJ.Ewald.Code
