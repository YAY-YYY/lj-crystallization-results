import LJ.Step

/-! One coset of the sharp trial point. -/
namespace LJ.Exact
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem trial60_0 : total 0 (slab 18 2000 1333 6 0 0) = 0 := rfl

private theorem trial60slab0 : slab 18 2000 1333 6 0 0 0 = 0 := by decide +kernel
private theorem trial60_1 : total 1 (slab 18 2000 1333 6 0 0) = 0 :=
  total_step trial60_0 trial60slab0

private theorem trial60slab1 : slab 18 2000 1333 6 0 0 1 = 0 := by decide +kernel
private theorem trial60_2 : total 2 (slab 18 2000 1333 6 0 0) = 0 :=
  total_step trial60_1 trial60slab1

private theorem trial60slab2 : slab 18 2000 1333 6 0 0 2 = 41 := by decide +kernel
private theorem trial60_3 : total 3 (slab 18 2000 1333 6 0 0) = 41 :=
  total_step trial60_2 trial60slab2

private theorem trial60slab3 : slab 18 2000 1333 6 0 0 3 = 160 := by decide +kernel
private theorem trial60_4 : total 4 (slab 18 2000 1333 6 0 0) = 201 :=
  total_step trial60_3 trial60slab3

private theorem trial60slab4 : slab 18 2000 1333 6 0 0 4 = 413 := by decide +kernel
private theorem trial60_5 : total 5 (slab 18 2000 1333 6 0 0) = 614 :=
  total_step trial60_4 trial60slab4

private theorem trial60slab5 : slab 18 2000 1333 6 0 0 5 = 1006 := by decide +kernel
private theorem trial60_6 : total 6 (slab 18 2000 1333 6 0 0) = 1620 :=
  total_step trial60_5 trial60slab5

private theorem trial60slab6 : slab 18 2000 1333 6 0 0 6 = 2459 := by decide +kernel
private theorem trial60_7 : total 7 (slab 18 2000 1333 6 0 0) = 4079 :=
  total_step trial60_6 trial60slab6

private theorem trial60slab7 : slab 18 2000 1333 6 0 0 7 = 6064 := by decide +kernel
private theorem trial60_8 : total 8 (slab 18 2000 1333 6 0 0) = 10143 :=
  total_step trial60_7 trial60slab7

private theorem trial60slab8 : slab 18 2000 1333 6 0 0 8 = 15997 := by decide +kernel
private theorem trial60_9 : total 9 (slab 18 2000 1333 6 0 0) = 26140 :=
  total_step trial60_8 trial60slab8

private theorem trial60slab9 : slab 18 2000 1333 6 0 0 9 = 46278 := by decide +kernel
private theorem trial60_10 : total 10 (slab 18 2000 1333 6 0 0) = 72418 :=
  total_step trial60_9 trial60slab9

private theorem trial60slab10 : slab 18 2000 1333 6 0 0 10 = 150774 := by decide +kernel
private theorem trial60_11 : total 11 (slab 18 2000 1333 6 0 0) = 223192 :=
  total_step trial60_10 trial60slab10

private theorem trial60slab11 : slab 18 2000 1333 6 0 0 11 = 573824 := by decide +kernel
private theorem trial60_12 : total 12 (slab 18 2000 1333 6 0 0) = 797016 :=
  total_step trial60_11 trial60slab11

private theorem trial60slab12 : slab 18 2000 1333 6 0 0 12 = 2681619 := by decide +kernel
private theorem trial60_13 : total 13 (slab 18 2000 1333 6 0 0) = 3478635 :=
  total_step trial60_12 trial60slab12

private theorem trial60slab13 : slab 18 2000 1333 6 0 0 13 = 16608972 := by decide +kernel
private theorem trial60_14 : total 14 (slab 18 2000 1333 6 0 0) = 20087607 :=
  total_step trial60_13 trial60slab13

private theorem trial60slab14 : slab 18 2000 1333 6 0 0 14 = 155107389 := by decide +kernel
private theorem trial60_15 : total 15 (slab 18 2000 1333 6 0 0) = 175194996 :=
  total_step trial60_14 trial60slab14

private theorem trial60slab15 : slab 18 2000 1333 6 0 0 15 = 2827603560 := by decide +kernel
private theorem trial60_16 : total 16 (slab 18 2000 1333 6 0 0) = 3002798556 :=
  total_step trial60_15 trial60slab15

private theorem trial60slab16 : slab 18 2000 1333 6 0 0 16 = 199002750948 := by decide +kernel
private theorem trial60_17 : total 17 (slab 18 2000 1333 6 0 0) = 202005549504 :=
  total_step trial60_16 trial60slab16

private theorem trial60slab17 : slab 18 2000 1333 6 0 0 17 = 200453721852212 := by decide +kernel
private theorem trial60_18 : total 18 (slab 18 2000 1333 6 0 0) = 200655727401716 :=
  total_step trial60_17 trial60slab17

private theorem trial60slab18 : slab 18 2000 1333 6 0 0 18 = 200776091112614 := by decide +kernel
private theorem trial60_19 : total 19 (slab 18 2000 1333 6 0 0) = 401431818514330 :=
  total_step trial60_18 trial60slab18

private theorem trial60slab19 : slab 18 2000 1333 6 0 0 19 = 200453721852212 := by decide +kernel
private theorem trial60_20 : total 20 (slab 18 2000 1333 6 0 0) = 601885540366542 :=
  total_step trial60_19 trial60slab19

private theorem trial60slab20 : slab 18 2000 1333 6 0 0 20 = 199002750948 := by decide +kernel
private theorem trial60_21 : total 21 (slab 18 2000 1333 6 0 0) = 602084543117490 :=
  total_step trial60_20 trial60slab20

private theorem trial60slab21 : slab 18 2000 1333 6 0 0 21 = 2827603560 := by decide +kernel
private theorem trial60_22 : total 22 (slab 18 2000 1333 6 0 0) = 602087370721050 :=
  total_step trial60_21 trial60slab21

private theorem trial60slab22 : slab 18 2000 1333 6 0 0 22 = 155107389 := by decide +kernel
private theorem trial60_23 : total 23 (slab 18 2000 1333 6 0 0) = 602087525828439 :=
  total_step trial60_22 trial60slab22

private theorem trial60slab23 : slab 18 2000 1333 6 0 0 23 = 16608972 := by decide +kernel
private theorem trial60_24 : total 24 (slab 18 2000 1333 6 0 0) = 602087542437411 :=
  total_step trial60_23 trial60slab23

private theorem trial60slab24 : slab 18 2000 1333 6 0 0 24 = 2681619 := by decide +kernel
private theorem trial60_25 : total 25 (slab 18 2000 1333 6 0 0) = 602087545119030 :=
  total_step trial60_24 trial60slab24

private theorem trial60slab25 : slab 18 2000 1333 6 0 0 25 = 573824 := by decide +kernel
private theorem trial60_26 : total 26 (slab 18 2000 1333 6 0 0) = 602087545692854 :=
  total_step trial60_25 trial60slab25

private theorem trial60slab26 : slab 18 2000 1333 6 0 0 26 = 150774 := by decide +kernel
private theorem trial60_27 : total 27 (slab 18 2000 1333 6 0 0) = 602087545843628 :=
  total_step trial60_26 trial60slab26

private theorem trial60slab27 : slab 18 2000 1333 6 0 0 27 = 46278 := by decide +kernel
private theorem trial60_28 : total 28 (slab 18 2000 1333 6 0 0) = 602087545889906 :=
  total_step trial60_27 trial60slab27

private theorem trial60slab28 : slab 18 2000 1333 6 0 0 28 = 15997 := by decide +kernel
private theorem trial60_29 : total 29 (slab 18 2000 1333 6 0 0) = 602087545905903 :=
  total_step trial60_28 trial60slab28

private theorem trial60slab29 : slab 18 2000 1333 6 0 0 29 = 6064 := by decide +kernel
private theorem trial60_30 : total 30 (slab 18 2000 1333 6 0 0) = 602087545911967 :=
  total_step trial60_29 trial60slab29

private theorem trial60slab30 : slab 18 2000 1333 6 0 0 30 = 2459 := by decide +kernel
private theorem trial60_31 : total 31 (slab 18 2000 1333 6 0 0) = 602087545914426 :=
  total_step trial60_30 trial60slab30

private theorem trial60slab31 : slab 18 2000 1333 6 0 0 31 = 1006 := by decide +kernel
private theorem trial60_32 : total 32 (slab 18 2000 1333 6 0 0) = 602087545915432 :=
  total_step trial60_31 trial60slab31

private theorem trial60slab32 : slab 18 2000 1333 6 0 0 32 = 413 := by decide +kernel
private theorem trial60_33 : total 33 (slab 18 2000 1333 6 0 0) = 602087545915845 :=
  total_step trial60_32 trial60slab32

private theorem trial60slab33 : slab 18 2000 1333 6 0 0 33 = 160 := by decide +kernel
private theorem trial60_34 : total 34 (slab 18 2000 1333 6 0 0) = 602087545916005 :=
  total_step trial60_33 trial60slab33

private theorem trial60slab34 : slab 18 2000 1333 6 0 0 34 = 41 := by decide +kernel
private theorem trial60_35 : total 35 (slab 18 2000 1333 6 0 0) = 602087545916046 :=
  total_step trial60_34 trial60slab34

private theorem trial60slab35 : slab 18 2000 1333 6 0 0 35 = 0 := by decide +kernel
private theorem trial60_36 : total 36 (slab 18 2000 1333 6 0 0) = 602087545916046 :=
  total_step trial60_35 trial60slab35

private theorem trial60slab36 : slab 18 2000 1333 6 0 0 36 = 0 := by decide +kernel
private theorem trial60_37 : total 37 (slab 18 2000 1333 6 0 0) = 602087545916046 :=
  total_step trial60_36 trial60slab36

theorem trial60 : part 18 2000 1333 6 0 0 = 602087545916046 := trial60_37

end LJ.Exact
