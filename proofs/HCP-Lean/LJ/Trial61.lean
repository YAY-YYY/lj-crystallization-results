import LJ.Step

/-! One coset of the sharp trial point. -/
namespace LJ.Exact
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem trial61_0 : total 0 (slab 18 2000 1333 6 0 1) = 0 := rfl

private theorem trial61slab0 : slab 18 2000 1333 6 0 1 0 = 0 := by decide +kernel
private theorem trial61_1 : total 1 (slab 18 2000 1333 6 0 1) = 0 :=
  total_step trial61_0 trial61slab0

private theorem trial61slab1 : slab 18 2000 1333 6 0 1 1 = 16 := by decide +kernel
private theorem trial61_2 : total 2 (slab 18 2000 1333 6 0 1) = 16 :=
  total_step trial61_1 trial61slab1

private theorem trial61slab2 : slab 18 2000 1333 6 0 1 2 = 76 := by decide +kernel
private theorem trial61_3 : total 3 (slab 18 2000 1333 6 0 1) = 92 :=
  total_step trial61_2 trial61slab2

private theorem trial61slab3 : slab 18 2000 1333 6 0 1 3 = 216 := by decide +kernel
private theorem trial61_4 : total 4 (slab 18 2000 1333 6 0 1) = 308 :=
  total_step trial61_3 trial61slab3

private theorem trial61slab4 : slab 18 2000 1333 6 0 1 4 = 564 := by decide +kernel
private theorem trial61_5 : total 5 (slab 18 2000 1333 6 0 1) = 872 :=
  total_step trial61_4 trial61slab4

private theorem trial61slab5 : slab 18 2000 1333 6 0 1 5 = 1366 := by decide +kernel
private theorem trial61_6 : total 6 (slab 18 2000 1333 6 0 1) = 2238 :=
  total_step trial61_5 trial61slab5

private theorem trial61slab6 : slab 18 2000 1333 6 0 1 6 = 3284 := by decide +kernel
private theorem trial61_7 : total 7 (slab 18 2000 1333 6 0 1) = 5522 :=
  total_step trial61_6 trial61slab6

private theorem trial61slab7 : slab 18 2000 1333 6 0 1 7 = 8320 := by decide +kernel
private theorem trial61_8 : total 8 (slab 18 2000 1333 6 0 1) = 13842 :=
  total_step trial61_7 trial61slab7

private theorem trial61slab8 : slab 18 2000 1333 6 0 1 8 = 22536 := by decide +kernel
private theorem trial61_9 : total 9 (slab 18 2000 1333 6 0 1) = 36378 :=
  total_step trial61_8 trial61slab8

private theorem trial61slab9 : slab 18 2000 1333 6 0 1 9 = 67598 := by decide +kernel
private theorem trial61_10 : total 10 (slab 18 2000 1333 6 0 1) = 103976 :=
  total_step trial61_9 trial61slab9

private theorem trial61slab10 : slab 18 2000 1333 6 0 1 10 = 230920 := by decide +kernel
private theorem trial61_11 : total 11 (slab 18 2000 1333 6 0 1) = 334896 :=
  total_step trial61_10 trial61slab10

private theorem trial61slab11 : slab 18 2000 1333 6 0 1 11 = 934840 := by decide +kernel
private theorem trial61_12 : total 12 (slab 18 2000 1333 6 0 1) = 1269736 :=
  total_step trial61_11 trial61slab11

private theorem trial61slab12 : slab 18 2000 1333 6 0 1 12 = 4749244 := by decide +kernel
private theorem trial61_13 : total 13 (slab 18 2000 1333 6 0 1) = 6018980 :=
  total_step trial61_12 trial61slab12

private theorem trial61slab13 : slab 18 2000 1333 6 0 1 13 = 33084494 := by decide +kernel
private theorem trial61_14 : total 14 (slab 18 2000 1333 6 0 1) = 39103474 :=
  total_step trial61_13 trial61slab13

private theorem trial61slab14 : slab 18 2000 1333 6 0 1 14 = 366737796 := by decide +kernel
private theorem trial61_15 : total 15 (slab 18 2000 1333 6 0 1) = 405841270 :=
  total_step trial61_14 trial61slab14

private theorem trial61slab15 : slab 18 2000 1333 6 0 1 15 = 8379649648 := by decide +kernel
private theorem trial61_16 : total 16 (slab 18 2000 1333 6 0 1) = 8785490918 :=
  total_step trial61_15 trial61slab15

private theorem trial61slab16 : slab 18 2000 1333 6 0 1 16 = 576869119688 := by decide +kernel
private theorem trial61_17 : total 17 (slab 18 2000 1333 6 0 1) = 585654610606 :=
  total_step trial61_16 trial61slab16

private theorem trial61slab17 : slab 18 2000 1333 6 0 1 17 = 206485334967246 := by decide +kernel
private theorem trial61_18 : total 18 (slab 18 2000 1333 6 0 1) = 207070989577852 :=
  total_step trial61_17 trial61slab17

private theorem trial61slab18 : slab 18 2000 1333 6 0 1 18 = 400960159573572 := by decide +kernel
private theorem trial61_19 : total 19 (slab 18 2000 1333 6 0 1) = 608031149151424 :=
  total_step trial61_18 trial61slab18

private theorem trial61slab19 : slab 18 2000 1333 6 0 1 19 = 3686972364218 := by decide +kernel
private theorem trial61_20 : total 20 (slab 18 2000 1333 6 0 1) = 611718121515642 :=
  total_step trial61_19 trial61slab19

private theorem trial61slab20 : slab 18 2000 1333 6 0 1 20 = 29726606724 := by decide +kernel
private theorem trial61_21 : total 21 (slab 18 2000 1333 6 0 1) = 611747848122366 :=
  total_step trial61_20 trial61slab20

private theorem trial61slab21 : slab 18 2000 1333 6 0 1 21 = 943966854 := by decide +kernel
private theorem trial61_22 : total 22 (slab 18 2000 1333 6 0 1) = 611748792089220 :=
  total_step trial61_21 trial61slab21

private theorem trial61slab22 : slab 18 2000 1333 6 0 1 22 = 69366484 := by decide +kernel
private theorem trial61_23 : total 23 (slab 18 2000 1333 6 0 1) = 611748861455704 :=
  total_step trial61_22 trial61slab22

private theorem trial61slab23 : slab 18 2000 1333 6 0 1 23 = 8707592 := by decide +kernel
private theorem trial61_24 : total 24 (slab 18 2000 1333 6 0 1) = 611748870163296 :=
  total_step trial61_23 trial61slab23

private theorem trial61slab24 : slab 18 2000 1333 6 0 1 24 = 1561496 := by decide +kernel
private theorem trial61_25 : total 25 (slab 18 2000 1333 6 0 1) = 611748871724792 :=
  total_step trial61_24 trial61slab24

private theorem trial61slab25 : slab 18 2000 1333 6 0 1 25 = 360290 := by decide +kernel
private theorem trial61_26 : total 26 (slab 18 2000 1333 6 0 1) = 611748872085082 :=
  total_step trial61_25 trial61slab25

private theorem trial61slab26 : slab 18 2000 1333 6 0 1 26 = 100172 := by decide +kernel
private theorem trial61_27 : total 27 (slab 18 2000 1333 6 0 1) = 611748872185254 :=
  total_step trial61_26 trial61slab26

private theorem trial61slab27 : slab 18 2000 1333 6 0 1 27 = 32102 := by decide +kernel
private theorem trial61_28 : total 28 (slab 18 2000 1333 6 0 1) = 611748872217356 :=
  total_step trial61_27 trial61slab27

private theorem trial61slab28 : slab 18 2000 1333 6 0 1 28 = 11488 := by decide +kernel
private theorem trial61_29 : total 29 (slab 18 2000 1333 6 0 1) = 611748872228844 :=
  total_step trial61_28 trial61slab28

private theorem trial61slab29 : slab 18 2000 1333 6 0 1 29 = 4460 := by decide +kernel
private theorem trial61_30 : total 30 (slab 18 2000 1333 6 0 1) = 611748872233304 :=
  total_step trial61_29 trial61slab29

private theorem trial61slab30 : slab 18 2000 1333 6 0 1 30 = 1808 := by decide +kernel
private theorem trial61_31 : total 31 (slab 18 2000 1333 6 0 1) = 611748872235112 :=
  total_step trial61_30 trial61slab30

private theorem trial61slab31 : slab 18 2000 1333 6 0 1 31 = 774 := by decide +kernel
private theorem trial61_32 : total 32 (slab 18 2000 1333 6 0 1) = 611748872235886 :=
  total_step trial61_31 trial61slab31

private theorem trial61slab32 : slab 18 2000 1333 6 0 1 32 = 308 := by decide +kernel
private theorem trial61_33 : total 33 (slab 18 2000 1333 6 0 1) = 611748872236194 :=
  total_step trial61_32 trial61slab32

private theorem trial61slab33 : slab 18 2000 1333 6 0 1 33 = 110 := by decide +kernel
private theorem trial61_34 : total 34 (slab 18 2000 1333 6 0 1) = 611748872236304 :=
  total_step trial61_33 trial61slab33

private theorem trial61slab34 : slab 18 2000 1333 6 0 1 34 = 28 := by decide +kernel
private theorem trial61_35 : total 35 (slab 18 2000 1333 6 0 1) = 611748872236332 :=
  total_step trial61_34 trial61slab34

private theorem trial61slab35 : slab 18 2000 1333 6 0 1 35 = 0 := by decide +kernel
private theorem trial61_36 : total 36 (slab 18 2000 1333 6 0 1) = 611748872236332 :=
  total_step trial61_35 trial61slab35

private theorem trial61slab36 : slab 18 2000 1333 6 0 1 36 = 0 := by decide +kernel
private theorem trial61_37 : total 37 (slab 18 2000 1333 6 0 1) = 611748872236332 :=
  total_step trial61_36 trial61slab36

theorem trial61 : part 18 2000 1333 6 0 1 = 611748872236332 := trial61_37

end LJ.Exact
