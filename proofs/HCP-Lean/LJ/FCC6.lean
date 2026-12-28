import LJ.SquareCode

namespace LJ.Exact
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem fc60_0 : total 0 (fcSlab 10 6 0) = 0 := rfl
private theorem fc60_s0 : fcSlab 10 6 0 0 = 4222 := by decide +kernel
private theorem fc60_1 : total 1 (fcSlab 10 6 0) = 4222 :=
  total_step fc60_0 fc60_s0
private theorem fc60_s1 : fcSlab 10 6 0 1 = 12494 := by decide +kernel
private theorem fc60_2 : total 2 (fcSlab 10 6 0) = 16716 :=
  total_step fc60_1 fc60_s1
private theorem fc60_s2 : fcSlab 10 6 0 2 = 41071 := by decide +kernel
private theorem fc60_3 : total 3 (fcSlab 10 6 0) = 57787 :=
  total_step fc60_2 fc60_s2
private theorem fc60_s3 : fcSlab 10 6 0 3 = 156938 := by decide +kernel
private theorem fc60_4 : total 4 (fcSlab 10 6 0) = 214725 :=
  total_step fc60_3 fc60_s3
private theorem fc60_s4 : fcSlab 10 6 0 4 = 734383 := by decide +kernel
private theorem fc60_5 : total 5 (fcSlab 10 6 0) = 949108 :=
  total_step fc60_4 fc60_s4
private theorem fc60_s5 : fcSlab 10 6 0 5 = 4549046 := by decide +kernel
private theorem fc60_6 : total 6 (fcSlab 10 6 0) = 5498154 :=
  total_step fc60_5 fc60_s5
private theorem fc60_s6 : fcSlab 10 6 0 6 = 42374446 := by decide +kernel
private theorem fc60_7 : total 7 (fcSlab 10 6 0) = 47872600 :=
  total_step fc60_6 fc60_s6
private theorem fc60_s7 : fcSlab 10 6 0 7 = 754677526 := by decide +kernel
private theorem fc60_8 : total 8 (fcSlab 10 6 0) = 802550126 :=
  total_step fc60_7 fc60_s7
private theorem fc60_s8 : fcSlab 10 6 0 8 = 46334046472 := by decide +kernel
private theorem fc60_9 : total 9 (fcSlab 10 6 0) = 47136596598 :=
  total_step fc60_8 fc60_s8
private theorem fc60_s9 : fcSlab 10 6 0 9 = 103514445088580 := by decide +kernel
private theorem fc60_10 : total 10 (fcSlab 10 6 0) = 103561581685178 :=
  total_step fc60_9 fc60_s9
private theorem fc60_s10 : fcSlab 10 6 0 10 = 203733415086344 := by decide +kernel
private theorem fc60_11 : total 11 (fcSlab 10 6 0) = 307294996771522 :=
  total_step fc60_10 fc60_s10
private theorem fc60_s11 : fcSlab 10 6 0 11 = 103514445088580 := by decide +kernel
private theorem fc60_12 : total 12 (fcSlab 10 6 0) = 410809441860102 :=
  total_step fc60_11 fc60_s11
private theorem fc60_s12 : fcSlab 10 6 0 12 = 46334046472 := by decide +kernel
private theorem fc60_13 : total 13 (fcSlab 10 6 0) = 410855775906574 :=
  total_step fc60_12 fc60_s12
private theorem fc60_s13 : fcSlab 10 6 0 13 = 754677526 := by decide +kernel
private theorem fc60_14 : total 14 (fcSlab 10 6 0) = 410856530584100 :=
  total_step fc60_13 fc60_s13
private theorem fc60_s14 : fcSlab 10 6 0 14 = 42374446 := by decide +kernel
private theorem fc60_15 : total 15 (fcSlab 10 6 0) = 410856572958546 :=
  total_step fc60_14 fc60_s14
private theorem fc60_s15 : fcSlab 10 6 0 15 = 4549046 := by decide +kernel
private theorem fc60_16 : total 16 (fcSlab 10 6 0) = 410856577507592 :=
  total_step fc60_15 fc60_s15
private theorem fc60_s16 : fcSlab 10 6 0 16 = 734383 := by decide +kernel
private theorem fc60_17 : total 17 (fcSlab 10 6 0) = 410856578241975 :=
  total_step fc60_16 fc60_s16
private theorem fc60_s17 : fcSlab 10 6 0 17 = 156938 := by decide +kernel
private theorem fc60_18 : total 18 (fcSlab 10 6 0) = 410856578398913 :=
  total_step fc60_17 fc60_s17
private theorem fc60_s18 : fcSlab 10 6 0 18 = 41071 := by decide +kernel
private theorem fc60_19 : total 19 (fcSlab 10 6 0) = 410856578439984 :=
  total_step fc60_18 fc60_s18
private theorem fc60_s19 : fcSlab 10 6 0 19 = 12494 := by decide +kernel
private theorem fc60_20 : total 20 (fcSlab 10 6 0) = 410856578452478 :=
  total_step fc60_19 fc60_s19
private theorem fc60_s20 : fcSlab 10 6 0 20 = 4222 := by decide +kernel
private theorem fc60_21 : total 21 (fcSlab 10 6 0) = 410856578456700 :=
  total_step fc60_20 fc60_s20
private theorem fc60_part : fcPart 10 6 0 = 410856578456700 := fc60_21
private theorem fc61_0 : total 0 (fcSlab 10 6 1) = 0 := rfl
private theorem fc61_s0 : fcSlab 10 6 1 0 = 7182 := by decide +kernel
private theorem fc61_1 : total 1 (fcSlab 10 6 1) = 7182 :=
  total_step fc61_0 fc61_s0
private theorem fc61_s1 : fcSlab 10 6 1 1 = 22312 := by decide +kernel
private theorem fc61_2 : total 2 (fcSlab 10 6 1) = 29494 :=
  total_step fc61_1 fc61_s1
private theorem fc61_s2 : fcSlab 10 6 1 2 = 78570 := by decide +kernel
private theorem fc61_3 : total 3 (fcSlab 10 6 1) = 108064 :=
  total_step fc61_2 fc61_s2
private theorem fc61_s3 : fcSlab 10 6 1 3 = 329624 := by decide +kernel
private theorem fc61_4 : total 4 (fcSlab 10 6 1) = 437688 :=
  total_step fc61_3 fc61_s3
private theorem fc61_s4 : fcSlab 10 6 1 4 = 1753568 := by decide +kernel
private theorem fc61_5 : total 5 (fcSlab 10 6 1) = 2191256 :=
  total_step fc61_4 fc61_s4
private theorem fc61_s5 : fcSlab 10 6 1 5 = 13047082 := by decide +kernel
private theorem fc61_6 : total 6 (fcSlab 10 6 1) = 15238338 :=
  total_step fc61_5 fc61_s5
private theorem fc61_s6 : fcSlab 10 6 1 6 = 160965532 := by decide +kernel
private theorem fc61_7 : total 7 (fcSlab 10 6 1) = 176203870 :=
  total_step fc61_6 fc61_s6
private theorem fc61_s7 : fcSlab 10 6 1 7 = 4590247716 := by decide +kernel
private theorem fc61_8 : total 8 (fcSlab 10 6 1) = 4766451586 :=
  total_step fc61_7 fc61_s7
private theorem fc61_s8 : fcSlab 10 6 1 8 = 579392956524 := by decide +kernel
private theorem fc61_9 : total 9 (fcSlab 10 6 1) = 584159408110 :=
  total_step fc61_8 fc61_s8
private theorem fc61_s9 : fcSlab 10 6 1 9 = 400581561172112 := by decide +kernel
private theorem fc61_10 : total 10 (fcSlab 10 6 1) = 401165720580222 :=
  total_step fc61_9 fc61_s9
private theorem fc61_s10 : fcSlab 10 6 1 10 = 400581561172112 := by decide +kernel
private theorem fc61_11 : total 11 (fcSlab 10 6 1) = 801747281752334 :=
  total_step fc61_10 fc61_s10
private theorem fc61_s11 : fcSlab 10 6 1 11 = 579392956524 := by decide +kernel
private theorem fc61_12 : total 12 (fcSlab 10 6 1) = 802326674708858 :=
  total_step fc61_11 fc61_s11
private theorem fc61_s12 : fcSlab 10 6 1 12 = 4590247716 := by decide +kernel
private theorem fc61_13 : total 13 (fcSlab 10 6 1) = 802331264956574 :=
  total_step fc61_12 fc61_s12
private theorem fc61_s13 : fcSlab 10 6 1 13 = 160965532 := by decide +kernel
private theorem fc61_14 : total 14 (fcSlab 10 6 1) = 802331425922106 :=
  total_step fc61_13 fc61_s13
private theorem fc61_s14 : fcSlab 10 6 1 14 = 13047082 := by decide +kernel
private theorem fc61_15 : total 15 (fcSlab 10 6 1) = 802331438969188 :=
  total_step fc61_14 fc61_s14
private theorem fc61_s15 : fcSlab 10 6 1 15 = 1753568 := by decide +kernel
private theorem fc61_16 : total 16 (fcSlab 10 6 1) = 802331440722756 :=
  total_step fc61_15 fc61_s15
private theorem fc61_s16 : fcSlab 10 6 1 16 = 329624 := by decide +kernel
private theorem fc61_17 : total 17 (fcSlab 10 6 1) = 802331441052380 :=
  total_step fc61_16 fc61_s16
private theorem fc61_s17 : fcSlab 10 6 1 17 = 78570 := by decide +kernel
private theorem fc61_18 : total 18 (fcSlab 10 6 1) = 802331441130950 :=
  total_step fc61_17 fc61_s17
private theorem fc61_s18 : fcSlab 10 6 1 18 = 22312 := by decide +kernel
private theorem fc61_19 : total 19 (fcSlab 10 6 1) = 802331441153262 :=
  total_step fc61_18 fc61_s18
private theorem fc61_s19 : fcSlab 10 6 1 19 = 7182 := by decide +kernel
private theorem fc61_20 : total 20 (fcSlab 10 6 1) = 802331441160444 :=
  total_step fc61_19 fc61_s19
private theorem fc61_s20 : fcSlab 10 6 1 20 = 2500 := by decide +kernel
private theorem fc61_21 : total 21 (fcSlab 10 6 1) = 802331441162944 :=
  total_step fc61_20 fc61_s20
private theorem fc61_part : fcPart 10 6 1 = 802331441162944 := fc61_21
theorem fc6 : fcUnits 10 6 = 1213188019619644 := by rw [fcUnits,fc60_part,fc61_part]

end LJ.Exact
