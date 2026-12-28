import LJ.C7.Offers
import LJ.C7.F127
import LJ.C7.F128
import LJ.C7.F129
import LJ.C7.F130
import LJ.C7.F131

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
theorem z13_21_22_ok : Q.Covered grid (book g offers) (13,21,22) cube :=
  (Q.Covered.free z13_21_22_)
theorem z13_21_23_ok : Q.Covered grid (book g offers) (13,21,23) cube :=
  (Q.Covered.free z13_21_23_)
def z13_21_24_lllllc : List Claim := [⟨19,⟨1352813597000000,1411713109281250,462627910781359287,-100081754630905200,845000000000000000000000,75962,7181925472777,75962,7181925472777,0,⟨113929535793590,112218852591607,117607859650081,115885094999510,115841577514600,114093175641674,119544528587521,117782812421500⟩⟩⟩,⟨2,⟨1352813597000000,1411713109281250,603181307186951769041,-130484553015003690400,132031250000000000000000,157073,14432830238662,0,0,0,⟨113929535793590,112218852591607,117607859650081,115885094999510,115841577514600,114093175641674,119544528587521,117782812421500⟩⟩⟩]
theorem z13_21_24_lllllh : LJ.Edge.check grid offers (13,21,24) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z13_21_24_lllllb z13_21_24_lllllc = true := by decide +kernel
def z13_21_24_llllrlc : List Claim := [⟨19,⟨2811626655925000,2882325730843750,462627910781359287,-100081754630905200,845000000000000000000000,77342,7310077131399,77342,7310077131399,0,⟨112218852591607,111349314643940,115885094999510,115007012910780,114093175641674,113204813138524,117782812421500,116885370314240⟩⟩⟩,⟨2,⟨2811626655925000,2882325730843750,603181307186951769041,-130484553015003690400,132031250000000000000000,158880,14586214182648,0,0,0,⟨112218852591607,111349314643940,115885094999510,115007012910780,114093175641674,113204813138524,117782812421500,116885370314240⟩⟩⟩]
theorem z13_21_24_llllrlh : LJ.Edge.check grid offers (13,21,24) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) z13_21_24_llllrlb z13_21_24_llllrlc = true := by decide +kernel
def z13_21_24_llllrrllc : List Claim := [⟨19,⟨11458505547550000,11588202435656250,462627910781359287,-100081754630905200,845000000000000000000000,79466,7507074300956,79466,7507074300956,0,⟨111349314643940,111130441067212,115007012910780,114785757062309,113204813138524,112981235735129,116885370314240,116659285034068⟩⟩⟩,⟨2,⟨11458505547550000,11588202435656250,603181307186951769041,-130484553015003690400,132031250000000000000000,159929,14675060817735,0,0,0,⟨111349314643940,111130441067212,115007012910780,114785757062309,113204813138524,112981235735129,116885370314240,116659285034068⟩⟩⟩]
theorem z13_21_24_llllrrllh : LJ.Edge.check grid offers (13,21,24) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) z13_21_24_llllrrllb z13_21_24_llllrrllc = true := by decide +kernel
theorem z13_21_24_ok : Q.Covered grid (book g offers) (13,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z13_21_24_lllll (funded g offers_ready z13_21_24_lllllc z13_21_24_lllllh)) (Q.Covered.split 2 (Q.Covered.charge z13_21_24_llllrl (funded g offers_ready z13_21_24_llllrlc z13_21_24_llllrlh)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z13_21_24_llllrrll (funded g offers_ready z13_21_24_llllrrllc z13_21_24_llllrrllh)) (Q.Covered.free z13_21_24_llllrrlr)) (Q.Covered.free z13_21_24_llllrrr)))) (Q.Covered.free z13_21_24_lllr)) (Q.Covered.free z13_21_24_llr)) (Q.Covered.free z13_21_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z13_21_24_rll) (Q.Covered.free z13_21_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z13_21_24_rrl) (Q.Covered.split 2 (Q.Covered.free z13_21_24_rrrl) (Q.Covered.free z13_21_24_rrrr)))))
theorem z13_22_22_ok : Q.Covered grid (book g offers) (13,22,22) cube :=
  (Q.Covered.free z13_22_22_)
theorem z13_22_23_ok : Q.Covered grid (book g offers) (13,22,23) cube :=
  (Q.Covered.free z13_22_23_)
def z13_22_24_lllllc : List Claim := [⟨19,⟨1424410974000000,1494552159855000,462627910781359287,-100081754630905200,845000000000000000000000,52240,4961679185439,52240,4961679185439,0,⟨117607859650081,115885301944175,123220249894376,121527242097303,119544528587521,117781605873328,125213946388103,123477372548160⟩⟩⟩,⟨2,⟨1424410974000000,1494552159855000,603181307186951769041,-130484553015003690400,132031250000000000000000,156159,14355085610702,0,0,0,⟨117607859650081,115885301944175,123220249894376,121527242097303,119544528587521,117781605873328,125213946388103,123477372548160⟩⟩⟩]
theorem z13_22_24_lllllh : LJ.Edge.check grid offers (13,22,24) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z13_22_24_lllllb z13_22_24_lllllc = true := by decide +kernel
def z13_22_24_llllrllc : List Claim := [⟨19,⟨5939143305210000,6048349825275000,462627910781359287,-100081754630905200,845000000000000000000000,64069,6072642474557,64069,6072642474557,0,⟨115885301944175,115447702841214,121527242097303,121094268984922,117781605873328,117333953671151,123477372548160,123033616029112⟩⟩⟩,⟨2,⟨5939143305210000,6048349825275000,603181307186951769041,-130484553015003690400,132031250000000000000000,158045,14515389570883,0,0,0,⟨115885301944175,115447702841214,121527242097303,121094268984922,117781605873328,117333953671151,123477372548160,123033616029112⟩⟩⟩]
theorem z13_22_24_llllrllh : LJ.Edge.check grid offers (13,22,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) z13_22_24_llllrllb z13_22_24_llllrllc = true := by decide +kernel
def z13_22_24_llllrlrlc : List Claim := [⟨19,⟨11999036315025000,12166840836405000,462627910781359287,-100081754630905200,845000000000000000000000,68229,6461602641655,68229,6461602641655,0,⟨115447702841214,115227862020014,121094268984922,120876351856890,117333953671151,117109091271985,123033616029112,122810322485691⟩⟩⟩,⟨2,⟨11999036315025000,12166840836405000,603181307186951769041,-130484553015003690400,132031250000000000000000,158771,14576973985237,0,0,0,⟨115447702841214,115227862020014,121094268984922,120876351856890,117333953671151,117109091271985,123033616029112,122810322485691⟩⟩⟩]
theorem z13_22_24_llllrlrlh : LJ.Edge.check grid offers (13,22,24) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) z13_22_24_llllrlrlb z13_22_24_llllrlrlc = true := by decide +kernel
def z13_22_24_llllrlrrlc : List Claim := [⟨19,⟨24118822334655000,24376974249240000,462627910781359287,-100081754630905200,845000000000000000000000,70215,6646943449355,70215,6646943449355,0,⟨115227862020014,115007327279767,118198278958921,117977723832160,117109091271985,116883538084851,120104272434989,119878546178737⟩⟩⟩,⟨2,⟨24118822334655000,24376974249240000,603181307186951769041,-130484553015003690400,132031250000000000000000,159130,14607401418843,0,0,0,⟨115227862020014,115007327279767,118198278958921,117977723832160,117109091271985,116883538084851,120104272434989,119878546178737⟩⟩⟩]
theorem z13_22_24_llllrlrrlh : LJ.Edge.check grid offers (13,22,24) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) z13_22_24_llllrlrrlb z13_22_24_llllrlrrlc = true := by decide +kernel
def z13_22_24_llllrrllllc : List Claim := [⟨19,⟨48479144078520000,48886148387250000,462627910781359287,-100081754630905200,845000000000000000000000,72145,6826832719635,72145,6826832719635,0,⟨115007327279767,114896799718034,117977723832160,117867144387401,116883538084851,116770502430774,119878546178737,119765383497438⟩⟩⟩,⟨2,⟨48479144078520000,48886148387250000,603181307186951769041,-130484553015003690400,132031250000000000000000,159485,14637473210606,0,0,0,⟨115007327279767,114896799718034,117977723832160,117867144387401,116883538084851,116770502430774,119878546178737,119765383497438⟩⟩⟩]
theorem z13_22_24_llllrrllllh : LJ.Edge.check grid offers (13,22,24) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) z13_22_24_llllrrllllb z13_22_24_llllrrllllc = true := by decide +kernel
def z13_22_24_llllrrlllrlc : List Claim := [⟨19,⟨97199787566250000,97826551995600000,462627910781359287,-100081754630905200,845000000000000000000000,73091,6914923435179,73091,6914923435179,0,⟨114896799718034,114786098698560,116419706030994,116308863894151,116770502430774,116657294050035,118305256498189,118191872428434⟩⟩⟩,⟨2,⟨97199787566250000,97826551995600000,603181307186951769041,-130484553015003690400,132031250000000000000000,159661,14652375905054,0,0,0,⟨114896799718034,114786098698560,116419706030994,116308863894151,116770502430774,116657294050035,118305256498189,118191872428434⟩⟩⟩]
theorem z13_22_24_llllrrlllrlh : LJ.Edge.check grid offers (13,22,24) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 1 Cell.left) z13_22_24_llllrrlllrlb z13_22_24_llllrrlllrlc = true := by decide +kernel
theorem z13_22_24_ok : Q.Covered grid (book g offers) (13,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z13_22_24_lllll (funded g offers_ready z13_22_24_lllllc z13_22_24_lllllh)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z13_22_24_llllrll (funded g offers_ready z13_22_24_llllrllc z13_22_24_llllrllh)) (Q.Covered.split 2 (Q.Covered.charge z13_22_24_llllrlrl (funded g offers_ready z13_22_24_llllrlrlc z13_22_24_llllrlrlh)) (Q.Covered.split 1 (Q.Covered.charge z13_22_24_llllrlrrl (funded g offers_ready z13_22_24_llllrlrrlc z13_22_24_llllrlrrlh)) (Q.Covered.free z13_22_24_llllrlrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z13_22_24_llllrrllll (funded g offers_ready z13_22_24_llllrrllllc z13_22_24_llllrrllllh)) (Q.Covered.split 1 (Q.Covered.charge z13_22_24_llllrrlllrl (funded g offers_ready z13_22_24_llllrrlllrlc z13_22_24_llllrrlllrlh)) (Q.Covered.free z13_22_24_llllrrlllrr))) (Q.Covered.free z13_22_24_llllrrllr)) (Q.Covered.free z13_22_24_llllrrlr)) (Q.Covered.free z13_22_24_llllrrr)))) (Q.Covered.free z13_22_24_lllr)) (Q.Covered.free z13_22_24_llr)) (Q.Covered.split 2 (Q.Covered.free z13_22_24_lrl) (Q.Covered.free z13_22_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z13_22_24_rll) (Q.Covered.free z13_22_24_rlr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z13_22_24_rrll) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z13_22_24_rrlrll) (Q.Covered.free z13_22_24_rrlrlr)) (Q.Covered.split 2 (Q.Covered.free z13_22_24_rrlrrl) (Q.Covered.free z13_22_24_rrlrrr)))) (Q.Covered.split 2 (Q.Covered.free z13_22_24_rrrl) (Q.Covered.free z13_22_24_rrrr)))))
theorem z13_23_23_ok : Q.Covered grid (book g offers) (13,23,23) cube :=
  (Q.Covered.free z13_23_23_)
theorem z13_23_24_ok : Q.Covered grid (book g offers) (13,23,24) cube :=
  (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z13_23_24_lll) (Q.Covered.split 2 (Q.Covered.free z13_23_24_llrl) (Q.Covered.free z13_23_24_llrr))) (Q.Covered.split 2 (Q.Covered.free z13_23_24_lrl) (Q.Covered.split 2 (Q.Covered.free z13_23_24_lrrl) (Q.Covered.free z13_23_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.free z13_23_24_rl) (Q.Covered.split 2 (Q.Covered.free z13_23_24_rrl) (Q.Covered.free z13_23_24_rrr))))
theorem z14_14_14_ok : Q.Covered grid (book g offers) (14,14,14) cube :=
  (Q.Covered.free z14_14_14_)
theorem z14_14_15_ok : Q.Covered grid (book g offers) (14,14,15) cube :=
  (Q.Covered.free z14_14_15_)
theorem z14_14_16_ok : Q.Covered grid (book g offers) (14,14,16) cube :=
  (Q.Covered.free z14_14_16_)
theorem z14_14_17_ok : Q.Covered grid (book g offers) (14,14,17) cube :=
  (Q.Covered.free z14_14_17_)
theorem z14_14_18_ok : Q.Covered grid (book g offers) (14,14,18) cube :=
  (Q.Covered.free z14_14_18_)
theorem z14_14_19_ok : Q.Covered grid (book g offers) (14,14,19) cube :=
  (Q.Covered.free z14_14_19_)
theorem z14_14_20_ok : Q.Covered grid (book g offers) (14,14,20) cube :=
  (Q.Covered.free z14_14_20_)
theorem z14_14_21_ok : Q.Covered grid (book g offers) (14,14,21) cube :=
  (Q.Covered.free z14_14_21_)
theorem z14_14_22_ok : Q.Covered grid (book g offers) (14,14,22) cube :=
  (Q.Covered.free z14_14_22_)
theorem z14_14_23_ok : Q.Covered grid (book g offers) (14,14,23) cube :=
  (Q.Covered.free z14_14_23_)
theorem z14_14_24_ok : Q.Covered grid (book g offers) (14,14,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z14_14_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_14_24_rll) (Q.Covered.free z14_14_24_rlr)) (Q.Covered.free z14_14_24_rr)))
theorem z14_15_15_ok : Q.Covered grid (book g offers) (14,15,15) cube :=
  (Q.Covered.free z14_15_15_)
theorem z14_15_16_ok : Q.Covered grid (book g offers) (14,15,16) cube :=
  (Q.Covered.free z14_15_16_)
theorem z14_15_17_ok : Q.Covered grid (book g offers) (14,15,17) cube :=
  (Q.Covered.free z14_15_17_)
theorem z14_15_18_ok : Q.Covered grid (book g offers) (14,15,18) cube :=
  (Q.Covered.free z14_15_18_)
theorem z14_15_19_ok : Q.Covered grid (book g offers) (14,15,19) cube :=
  (Q.Covered.free z14_15_19_)
theorem z14_15_20_ok : Q.Covered grid (book g offers) (14,15,20) cube :=
  (Q.Covered.free z14_15_20_)
theorem z14_15_21_ok : Q.Covered grid (book g offers) (14,15,21) cube :=
  (Q.Covered.free z14_15_21_)
theorem z14_15_22_ok : Q.Covered grid (book g offers) (14,15,22) cube :=
  (Q.Covered.free z14_15_22_)
theorem z14_15_23_ok : Q.Covered grid (book g offers) (14,15,23) cube :=
  (Q.Covered.free z14_15_23_)
theorem z14_15_24_ok : Q.Covered grid (book g offers) (14,15,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z14_15_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_15_24_rll) (Q.Covered.free z14_15_24_rlr)) (Q.Covered.free z14_15_24_rr)))
theorem z14_16_16_ok : Q.Covered grid (book g offers) (14,16,16) cube :=
  (Q.Covered.free z14_16_16_)
theorem z14_16_17_ok : Q.Covered grid (book g offers) (14,16,17) cube :=
  (Q.Covered.free z14_16_17_)
theorem z14_16_18_ok : Q.Covered grid (book g offers) (14,16,18) cube :=
  (Q.Covered.free z14_16_18_)
theorem z14_16_19_ok : Q.Covered grid (book g offers) (14,16,19) cube :=
  (Q.Covered.free z14_16_19_)
theorem z14_16_20_ok : Q.Covered grid (book g offers) (14,16,20) cube :=
  (Q.Covered.free z14_16_20_)
theorem z14_16_21_ok : Q.Covered grid (book g offers) (14,16,21) cube :=
  (Q.Covered.free z14_16_21_)
theorem z14_16_22_ok : Q.Covered grid (book g offers) (14,16,22) cube :=
  (Q.Covered.free z14_16_22_)
theorem z14_16_23_ok : Q.Covered grid (book g offers) (14,16,23) cube :=
  (Q.Covered.free z14_16_23_)
theorem z14_16_24_ok : Q.Covered grid (book g offers) (14,16,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z14_16_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_16_24_rll) (Q.Covered.free z14_16_24_rlr)) (Q.Covered.free z14_16_24_rr)))
theorem z14_17_17_ok : Q.Covered grid (book g offers) (14,17,17) cube :=
  (Q.Covered.free z14_17_17_)
theorem z14_17_18_ok : Q.Covered grid (book g offers) (14,17,18) cube :=
  (Q.Covered.free z14_17_18_)
theorem z14_17_19_ok : Q.Covered grid (book g offers) (14,17,19) cube :=
  (Q.Covered.free z14_17_19_)
theorem z14_17_20_ok : Q.Covered grid (book g offers) (14,17,20) cube :=
  (Q.Covered.free z14_17_20_)
theorem z14_17_21_ok : Q.Covered grid (book g offers) (14,17,21) cube :=
  (Q.Covered.free z14_17_21_)
theorem z14_17_22_ok : Q.Covered grid (book g offers) (14,17,22) cube :=
  (Q.Covered.free z14_17_22_)
theorem z14_17_23_ok : Q.Covered grid (book g offers) (14,17,23) cube :=
  (Q.Covered.free z14_17_23_)
theorem z14_17_24_ok : Q.Covered grid (book g offers) (14,17,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_17_24_ll) (Q.Covered.split 2 (Q.Covered.free z14_17_24_lrl) (Q.Covered.free z14_17_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_17_24_rll) (Q.Covered.free z14_17_24_rlr)) (Q.Covered.free z14_17_24_rr)))
theorem z14_18_18_ok : Q.Covered grid (book g offers) (14,18,18) cube :=
  (Q.Covered.free z14_18_18_)
theorem z14_18_19_ok : Q.Covered grid (book g offers) (14,18,19) cube :=
  (Q.Covered.free z14_18_19_)
theorem z14_18_20_ok : Q.Covered grid (book g offers) (14,18,20) cube :=
  (Q.Covered.free z14_18_20_)
theorem z14_18_21_ok : Q.Covered grid (book g offers) (14,18,21) cube :=
  (Q.Covered.free z14_18_21_)
theorem z14_18_22_ok : Q.Covered grid (book g offers) (14,18,22) cube :=
  (Q.Covered.free z14_18_22_)
theorem z14_18_23_ok : Q.Covered grid (book g offers) (14,18,23) cube :=
  (Q.Covered.free z14_18_23_)
theorem z14_18_24_ok : Q.Covered grid (book g offers) (14,18,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_18_24_ll) (Q.Covered.split 2 (Q.Covered.free z14_18_24_lrl) (Q.Covered.free z14_18_24_lrr))) (Q.Covered.split 2 (Q.Covered.free z14_18_24_rl) (Q.Covered.free z14_18_24_rr)))
theorem z14_19_19_ok : Q.Covered grid (book g offers) (14,19,19) cube :=
  (Q.Covered.free z14_19_19_)
theorem z14_19_20_ok : Q.Covered grid (book g offers) (14,19,20) cube :=
  (Q.Covered.free z14_19_20_)
theorem z14_19_21_ok : Q.Covered grid (book g offers) (14,19,21) cube :=
  (Q.Covered.free z14_19_21_)
theorem z14_19_22_ok : Q.Covered grid (book g offers) (14,19,22) cube :=
  (Q.Covered.free z14_19_22_)
theorem z14_19_23_ok : Q.Covered grid (book g offers) (14,19,23) cube :=
  (Q.Covered.free z14_19_23_)
theorem z14_19_24_ok : Q.Covered grid (book g offers) (14,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z14_19_24_l) (Q.Covered.split 2 (Q.Covered.free z14_19_24_rl) (Q.Covered.split 2 (Q.Covered.free z14_19_24_rrl) (Q.Covered.free z14_19_24_rrr))))
theorem z14_20_20_ok : Q.Covered grid (book g offers) (14,20,20) cube :=
  (Q.Covered.free z14_20_20_)
theorem z14_20_21_ok : Q.Covered grid (book g offers) (14,20,21) cube :=
  (Q.Covered.free z14_20_21_)
theorem z14_20_22_ok : Q.Covered grid (book g offers) (14,20,22) cube :=
  (Q.Covered.free z14_20_22_)
theorem z14_20_23_ok : Q.Covered grid (book g offers) (14,20,23) cube :=
  (Q.Covered.free z14_20_23_)
def z14_20_24_lllllc : List Claim := [⟨19,⟨1331499031000000,1386696336882500,462627910781359287,-100081754630905200,845000000000000000000000,97921,9205089241307,97921,9205089241307,0,⟨113025215392348,111298048677486,115841577514600,114093395766384,114901940584418,113138976391148,117732985203410,115948302018391⟩⟩⟩,⟨2,⟨1331499031000000,1386696336882500,603181307186951769041,-130484553015003690400,132031250000000000000000,154164,14185018267339,0,0,0,⟨113025215392348,111298048677486,115841577514600,114093395766384,114901940584418,113138976391148,117732985203410,115948302018391⟩⟩⟩]
theorem z14_20_24_lllllh : LJ.Edge.check grid offers (14,20,24) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z14_20_24_lllllb z14_20_24_lllllc = true := by decide +kernel
theorem z14_20_24_ok : Q.Covered grid (book g offers) (14,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z14_20_24_lllll (funded g offers_ready z14_20_24_lllllc z14_20_24_lllllh)) (Q.Covered.free z14_20_24_llllr)) (Q.Covered.free z14_20_24_lllr)) (Q.Covered.free z14_20_24_llr)) (Q.Covered.free z14_20_24_lr)) (Q.Covered.split 2 (Q.Covered.free z14_20_24_rl) (Q.Covered.split 2 (Q.Covered.free z14_20_24_rrl) (Q.Covered.free z14_20_24_rrr))))
theorem z14_21_21_ok : Q.Covered grid (book g offers) (14,21,21) cube :=
  (Q.Covered.free z14_21_21_)
theorem z14_21_22_ok : Q.Covered grid (book g offers) (14,21,22) cube :=
  (Q.Covered.free z14_21_22_)
theorem z14_21_23_ok : Q.Covered grid (book g offers) (14,21,23) cube :=
  (Q.Covered.free z14_21_23_)
def z14_21_24_lllllc : List Claim := [⟨19,⟨1377545107000000,1439132478500000,462627910781359287,-100081754630905200,845000000000000000000000,69911,6618588144654,69911,6618588144654,0,⟨115841577514600,114093728021951,119544528587521,117782288043717,117732985203410,115947684602364,121461918033175,119660884271997⟩⟩⟩,⟨2,⟨1377545107000000,1439132478500000,603181307186951769041,-130484553015003690400,132031250000000000000000,151778,13980954461050,0,0,0,⟨115841577514600,114093728021951,119544528587521,117782288043717,117732985203410,115947684602364,121461918033175,119660884271997⟩⟩⟩]
theorem z14_21_24_lllllh : LJ.Edge.check grid offers (14,21,24) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z14_21_24_lllllb z14_21_24_lllllc = true := by decide +kernel
theorem z14_21_24_ok : Q.Covered grid (book g offers) (14,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z14_21_24_lllll (funded g offers_ready z14_21_24_lllllc z14_21_24_lllllh)) (Q.Covered.free z14_21_24_llllr)) (Q.Covered.free z14_21_24_lllr)) (Q.Covered.free z14_21_24_llr)) (Q.Covered.free z14_21_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_21_24_rll) (Q.Covered.free z14_21_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z14_21_24_rrl) (Q.Covered.free z14_21_24_rrr))))
theorem z14_22_22_ok : Q.Covered grid (book g offers) (14,22,22) cube :=
  (Q.Covered.free z14_22_22_)
theorem z14_22_23_ok : Q.Covered grid (book g offers) (14,22,23) cube :=
  (Q.Covered.free z14_22_23_)
theorem z14_22_24_ok : Q.Covered grid (book g offers) (14,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_22_24_llll) (Q.Covered.free z14_22_24_lllr)) (Q.Covered.free z14_22_24_llr)) (Q.Covered.free z14_22_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_22_24_rll) (Q.Covered.free z14_22_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z14_22_24_rrl) (Q.Covered.free z14_22_24_rrr))))
theorem z14_23_23_ok : Q.Covered grid (book g offers) (14,23,23) cube :=
  (Q.Covered.free z14_23_23_)
theorem z14_23_24_ok : Q.Covered grid (book g offers) (14,23,24) cube :=
  (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z14_23_24_lll) (Q.Covered.free z14_23_24_llr)) (Q.Covered.split 2 (Q.Covered.free z14_23_24_lrl) (Q.Covered.split 2 (Q.Covered.free z14_23_24_lrrl) (Q.Covered.free z14_23_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.free z14_23_24_rl) (Q.Covered.split 2 (Q.Covered.free z14_23_24_rrl) (Q.Covered.free z14_23_24_rrr))))
theorem z15_15_15_ok : Q.Covered grid (book g offers) (15,15,15) cube :=
  (Q.Covered.free z15_15_15_)
theorem z15_15_16_ok : Q.Covered grid (book g offers) (15,15,16) cube :=
  (Q.Covered.free z15_15_16_)
theorem z15_15_17_ok : Q.Covered grid (book g offers) (15,15,17) cube :=
  (Q.Covered.free z15_15_17_)
theorem z15_15_18_ok : Q.Covered grid (book g offers) (15,15,18) cube :=
  (Q.Covered.free z15_15_18_)
theorem z15_15_19_ok : Q.Covered grid (book g offers) (15,15,19) cube :=
  (Q.Covered.free z15_15_19_)
theorem z15_15_20_ok : Q.Covered grid (book g offers) (15,15,20) cube :=
  (Q.Covered.free z15_15_20_)
theorem z15_15_21_ok : Q.Covered grid (book g offers) (15,15,21) cube :=
  (Q.Covered.free z15_15_21_)
theorem z15_15_22_ok : Q.Covered grid (book g offers) (15,15,22) cube :=
  (Q.Covered.free z15_15_22_)
theorem z15_15_23_ok : Q.Covered grid (book g offers) (15,15,23) cube :=
  (Q.Covered.free z15_15_23_)
theorem z15_15_24_ok : Q.Covered grid (book g offers) (15,15,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z15_15_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_15_24_rll) (Q.Covered.free z15_15_24_rlr)) (Q.Covered.free z15_15_24_rr)))
theorem z15_16_16_ok : Q.Covered grid (book g offers) (15,16,16) cube :=
  (Q.Covered.free z15_16_16_)
theorem z15_16_17_ok : Q.Covered grid (book g offers) (15,16,17) cube :=
  (Q.Covered.free z15_16_17_)
theorem z15_16_18_ok : Q.Covered grid (book g offers) (15,16,18) cube :=
  (Q.Covered.free z15_16_18_)
theorem z15_16_19_ok : Q.Covered grid (book g offers) (15,16,19) cube :=
  (Q.Covered.free z15_16_19_)
theorem z15_16_20_ok : Q.Covered grid (book g offers) (15,16,20) cube :=
  (Q.Covered.free z15_16_20_)
theorem z15_16_21_ok : Q.Covered grid (book g offers) (15,16,21) cube :=
  (Q.Covered.free z15_16_21_)
theorem z15_16_22_ok : Q.Covered grid (book g offers) (15,16,22) cube :=
  (Q.Covered.free z15_16_22_)
theorem z15_16_23_ok : Q.Covered grid (book g offers) (15,16,23) cube :=
  (Q.Covered.free z15_16_23_)
theorem z15_16_24_ok : Q.Covered grid (book g offers) (15,16,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z15_16_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_16_24_rll) (Q.Covered.free z15_16_24_rlr)) (Q.Covered.free z15_16_24_rr)))
theorem z15_17_17_ok : Q.Covered grid (book g offers) (15,17,17) cube :=
  (Q.Covered.free z15_17_17_)
theorem z15_17_18_ok : Q.Covered grid (book g offers) (15,17,18) cube :=
  (Q.Covered.free z15_17_18_)
theorem z15_17_19_ok : Q.Covered grid (book g offers) (15,17,19) cube :=
  (Q.Covered.free z15_17_19_)
theorem z15_17_20_ok : Q.Covered grid (book g offers) (15,17,20) cube :=
  (Q.Covered.free z15_17_20_)
theorem z15_17_21_ok : Q.Covered grid (book g offers) (15,17,21) cube :=
  (Q.Covered.free z15_17_21_)
theorem z15_17_22_ok : Q.Covered grid (book g offers) (15,17,22) cube :=
  (Q.Covered.free z15_17_22_)
theorem z15_17_23_ok : Q.Covered grid (book g offers) (15,17,23) cube :=
  (Q.Covered.free z15_17_23_)
theorem z15_17_24_ok : Q.Covered grid (book g offers) (15,17,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_17_24_ll) (Q.Covered.split 2 (Q.Covered.free z15_17_24_lrl) (Q.Covered.free z15_17_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_17_24_rll) (Q.Covered.free z15_17_24_rlr)) (Q.Covered.free z15_17_24_rr)))
theorem z15_18_18_ok : Q.Covered grid (book g offers) (15,18,18) cube :=
  (Q.Covered.free z15_18_18_)
theorem z15_18_19_ok : Q.Covered grid (book g offers) (15,18,19) cube :=
  (Q.Covered.free z15_18_19_)
theorem z15_18_20_ok : Q.Covered grid (book g offers) (15,18,20) cube :=
  (Q.Covered.free z15_18_20_)
theorem z15_18_21_ok : Q.Covered grid (book g offers) (15,18,21) cube :=
  (Q.Covered.split 1 (Q.Covered.free z15_18_21_l) (Q.Covered.free z15_18_21_r))
theorem z15_18_22_ok : Q.Covered grid (book g offers) (15,18,22) cube :=
  (Q.Covered.split 1 (Q.Covered.free z15_18_22_l) (Q.Covered.free z15_18_22_r))
theorem z15_18_23_ok : Q.Covered grid (book g offers) (15,18,23) cube :=
  (Q.Covered.free z15_18_23_)
theorem z15_18_24_ok : Q.Covered grid (book g offers) (15,18,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_18_24_ll) (Q.Covered.split 2 (Q.Covered.free z15_18_24_lrl) (Q.Covered.free z15_18_24_lrr))) (Q.Covered.split 2 (Q.Covered.free z15_18_24_rl) (Q.Covered.free z15_18_24_rr)))
theorem z15_19_19_ok : Q.Covered grid (book g offers) (15,19,19) cube :=
  (Q.Covered.free z15_19_19_)
theorem z15_19_20_ok : Q.Covered grid (book g offers) (15,19,20) cube :=
  (Q.Covered.free z15_19_20_)
theorem z15_19_21_ok : Q.Covered grid (book g offers) (15,19,21) cube :=
  (Q.Covered.free z15_19_21_)
theorem z15_19_22_ok : Q.Covered grid (book g offers) (15,19,22) cube :=
  (Q.Covered.free z15_19_22_)
theorem z15_19_23_ok : Q.Covered grid (book g offers) (15,19,23) cube :=
  (Q.Covered.free z15_19_23_)
theorem z15_19_24_ok : Q.Covered grid (book g offers) (15,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_19_24_ll) (Q.Covered.split 2 (Q.Covered.free z15_19_24_lrl) (Q.Covered.free z15_19_24_lrr))) (Q.Covered.split 2 (Q.Covered.free z15_19_24_rl) (Q.Covered.split 2 (Q.Covered.free z15_19_24_rrl) (Q.Covered.free z15_19_24_rrr))))
theorem z15_20_20_ok : Q.Covered grid (book g offers) (15,20,20) cube :=
  (Q.Covered.free z15_20_20_)
theorem z15_20_21_ok : Q.Covered grid (book g offers) (15,20,21) cube :=
  (Q.Covered.free z15_20_21_)
theorem z15_20_22_ok : Q.Covered grid (book g offers) (15,20,22) cube :=
  (Q.Covered.free z15_20_22_)
theorem z15_20_23_ok : Q.Covered grid (book g offers) (15,20,23) cube :=
  (Q.Covered.free z15_20_23_)
theorem z15_20_24_ok : Q.Covered grid (book g offers) (15,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z15_20_24_l) (Q.Covered.split 2 (Q.Covered.free z15_20_24_rl) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_20_24_rrll) (Q.Covered.split 2 (Q.Covered.free z15_20_24_rrlrl) (Q.Covered.free z15_20_24_rrlrr))) (Q.Covered.free z15_20_24_rrr))))
theorem z15_21_21_ok : Q.Covered grid (book g offers) (15,21,21) cube :=
  (Q.Covered.free z15_21_21_)
theorem z15_21_22_ok : Q.Covered grid (book g offers) (15,21,22) cube :=
  (Q.Covered.free z15_21_22_)
theorem z15_21_23_ok : Q.Covered grid (book g offers) (15,21,23) cube :=
  (Q.Covered.free z15_21_23_)
theorem z15_21_24_ok : Q.Covered grid (book g offers) (15,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_21_24_ll) (Q.Covered.free z15_21_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_21_24_rll) (Q.Covered.free z15_21_24_rlr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_21_24_rrll) (Q.Covered.split 2 (Q.Covered.free z15_21_24_rrlrl) (Q.Covered.free z15_21_24_rrlrr))) (Q.Covered.free z15_21_24_rrr))))
theorem z15_22_22_ok : Q.Covered grid (book g offers) (15,22,22) cube :=
  (Q.Covered.free z15_22_22_)
theorem z15_22_23_ok : Q.Covered grid (book g offers) (15,22,23) cube :=
  (Q.Covered.free z15_22_23_)
theorem z15_22_24_ok : Q.Covered grid (book g offers) (15,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_22_24_ll) (Q.Covered.free z15_22_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_22_24_rll) (Q.Covered.free z15_22_24_rlr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_22_24_rrll) (Q.Covered.split 1 (Q.Covered.free z15_22_24_rrlrl) (Q.Covered.split 2 (Q.Covered.free z15_22_24_rrlrrl) (Q.Covered.free z15_22_24_rrlrrr)))) (Q.Covered.free z15_22_24_rrr))))
theorem z15_23_23_ok : Q.Covered grid (book g offers) (15,23,23) cube :=
  (Q.Covered.free z15_23_23_)
theorem z15_23_24_ok : Q.Covered grid (book g offers) (15,23,24) cube :=
  (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z15_23_24_lll) (Q.Covered.free z15_23_24_llr)) (Q.Covered.split 2 (Q.Covered.free z15_23_24_lrl) (Q.Covered.split 2 (Q.Covered.free z15_23_24_lrrl) (Q.Covered.free z15_23_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.free z15_23_24_rl) (Q.Covered.split 2 (Q.Covered.free z15_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z15_23_24_rrrl) (Q.Covered.free z15_23_24_rrrr)))))
theorem z16_16_16_ok : Q.Covered grid (book g offers) (16,16,16) cube :=
  (Q.Covered.free z16_16_16_)
theorem z16_16_17_ok : Q.Covered grid (book g offers) (16,16,17) cube :=
  (Q.Covered.free z16_16_17_)
theorem z16_16_18_ok : Q.Covered grid (book g offers) (16,16,18) cube :=
  (Q.Covered.free z16_16_18_)
theorem z16_16_19_ok : Q.Covered grid (book g offers) (16,16,19) cube :=
  (Q.Covered.free z16_16_19_)
theorem z16_16_20_ok : Q.Covered grid (book g offers) (16,16,20) cube :=
  (Q.Covered.free z16_16_20_)
theorem z16_16_21_ok : Q.Covered grid (book g offers) (16,16,21) cube :=
  (Q.Covered.free z16_16_21_)
theorem z16_16_22_ok : Q.Covered grid (book g offers) (16,16,22) cube :=
  (Q.Covered.free z16_16_22_)
theorem z16_16_23_ok : Q.Covered grid (book g offers) (16,16,23) cube :=
  (Q.Covered.free z16_16_23_)
theorem z16_16_24_ok : Q.Covered grid (book g offers) (16,16,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_16_24_ll) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_16_24_lrll) (Q.Covered.free z16_16_24_lrlr)) (Q.Covered.free z16_16_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_16_24_rll) (Q.Covered.free z16_16_24_rlr)) (Q.Covered.free z16_16_24_rr)))
theorem z16_17_17_ok : Q.Covered grid (book g offers) (16,17,17) cube :=
  (Q.Covered.free z16_17_17_)
theorem z16_17_18_ok : Q.Covered grid (book g offers) (16,17,18) cube :=
  (Q.Covered.free z16_17_18_)
theorem z16_17_19_ok : Q.Covered grid (book g offers) (16,17,19) cube :=
  (Q.Covered.free z16_17_19_)
theorem z16_17_20_ok : Q.Covered grid (book g offers) (16,17,20) cube :=
  (Q.Covered.free z16_17_20_)
theorem z16_17_21_ok : Q.Covered grid (book g offers) (16,17,21) cube :=
  (Q.Covered.free z16_17_21_)
theorem z16_17_22_ok : Q.Covered grid (book g offers) (16,17,22) cube :=
  (Q.Covered.free z16_17_22_)
theorem z16_17_23_ok : Q.Covered grid (book g offers) (16,17,23) cube :=
  (Q.Covered.free z16_17_23_)
def z16_17_24_rrrrlrrc : List Claim := [⟨16,⟨9572858669610000,10127144206080000,-588940613241172805616666715923101,70614841152216386812540360530000,52142172143574163589477539062500000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z16_17_24_rrrrlrrh : LJ.Edge.check grid offers (16,17,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) z16_17_24_rrrrlrrb z16_17_24_rrrrlrrc = true := by decide +kernel
theorem z16_17_24_ok : Q.Covered grid (book g offers) (16,17,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_17_24_ll) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_17_24_lrll) (Q.Covered.free z16_17_24_lrlr)) (Q.Covered.split 2 (Q.Covered.free z16_17_24_lrrl) (Q.Covered.free z16_17_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_17_24_rll) (Q.Covered.split 2 (Q.Covered.free z16_17_24_rlrl) (Q.Covered.free z16_17_24_rlrr))) (Q.Covered.split 2 (Q.Covered.free z16_17_24_rrl) (Q.Covered.split 2 (Q.Covered.free z16_17_24_rrrl) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z16_17_24_rrrrll) (Q.Covered.split 2 (Q.Covered.free z16_17_24_rrrrlrl) (Q.Covered.charge z16_17_24_rrrrlrr (funded g offers_ready z16_17_24_rrrrlrrc z16_17_24_rrrrlrrh)))) (Q.Covered.free z16_17_24_rrrrr))))))
theorem z16_18_18_ok : Q.Covered grid (book g offers) (16,18,18) cube :=
  (Q.Covered.free z16_18_18_)
theorem z16_18_19_ok : Q.Covered grid (book g offers) (16,18,19) cube :=
  (Q.Covered.free z16_18_19_)
theorem z16_18_20_ok : Q.Covered grid (book g offers) (16,18,20) cube :=
  (Q.Covered.free z16_18_20_)
theorem z16_18_21_ok : Q.Covered grid (book g offers) (16,18,21) cube :=
  (Q.Covered.split 1 (Q.Covered.free z16_18_21_l) (Q.Covered.free z16_18_21_r))
theorem z16_18_22_ok : Q.Covered grid (book g offers) (16,18,22) cube :=
  (Q.Covered.split 1 (Q.Covered.free z16_18_22_l) (Q.Covered.free z16_18_22_r))
theorem z16_18_23_ok : Q.Covered grid (book g offers) (16,18,23) cube :=
  (Q.Covered.split 2 (Q.Covered.free z16_18_23_l) (Q.Covered.free z16_18_23_r))
theorem z16_18_24_ok : Q.Covered grid (book g offers) (16,18,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_18_24_ll) (Q.Covered.split 2 (Q.Covered.free z16_18_24_lrl) (Q.Covered.split 2 (Q.Covered.free z16_18_24_lrrl) (Q.Covered.free z16_18_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.free z16_18_24_rl) (Q.Covered.split 2 (Q.Covered.free z16_18_24_rrl) (Q.Covered.split 2 (Q.Covered.free z16_18_24_rrrl) (Q.Covered.split 1 (Q.Covered.free z16_18_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z16_18_24_rrrrrl) (Q.Covered.free z16_18_24_rrrrrr)))))))
theorem z16_19_19_ok : Q.Covered grid (book g offers) (16,19,19) cube :=
  (Q.Covered.free z16_19_19_)
theorem z16_19_20_ok : Q.Covered grid (book g offers) (16,19,20) cube :=
  (Q.Covered.free z16_19_20_)
theorem z16_19_21_ok : Q.Covered grid (book g offers) (16,19,21) cube :=
  (Q.Covered.free z16_19_21_)
theorem z16_19_22_ok : Q.Covered grid (book g offers) (16,19,22) cube :=
  (Q.Covered.free z16_19_22_)
def z16_19_23_rc : List Claim := [⟨19,⟨8108125,8611250,-6485547904469234223,1601308074094483200,10900000000000000000000000,100223,9415024321783,100223,9415024321783,0,⟨114943525272465,112237836558315,119302832943782,116756628518552,118487179593863,115839132828420,122903958843554,120398804565209⟩⟩⟩,⟨2,⟨8108125,8611250,-101509098922562151457,25063008105566828800,20437500000000000000000,127804,11892675701624,0,0,0,⟨114943525272465,112237836558315,119302832943782,116756628518552,118487179593863,115839132828420,122903958843554,120398804565209⟩⟩⟩]
theorem z16_19_23_rh : LJ.Edge.check grid offers (16,19,23) (chop cube 2 Cell.right) z16_19_23_rb z16_19_23_rc = true := by decide +kernel
theorem z16_19_23_ok : Q.Covered grid (book g offers) (16,19,23) cube :=
  (Q.Covered.split 2 (Q.Covered.free z16_19_23_l) (Q.Covered.charge z16_19_23_r (funded g offers_ready z16_19_23_rc z16_19_23_rh)))
theorem z16_19_24_ok : Q.Covered grid (book g offers) (16,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_19_24_ll) (Q.Covered.split 2 (Q.Covered.free z16_19_24_lrl) (Q.Covered.free z16_19_24_lrr))) (Q.Covered.split 2 (Q.Covered.free z16_19_24_rl) (Q.Covered.split 2 (Q.Covered.free z16_19_24_rrl) (Q.Covered.split 2 (Q.Covered.free z16_19_24_rrrl) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z16_19_24_rrrrll) (Q.Covered.free z16_19_24_rrrrlr)) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z16_19_24_rrrrrll) (Q.Covered.split 1 (Q.Covered.free z16_19_24_rrrrrlrl) (Q.Covered.split 2 (Q.Covered.free z16_19_24_rrrrrlrrl) (Q.Covered.free z16_19_24_rrrrrlrrr)))) (Q.Covered.free z16_19_24_rrrrrr)))))))
theorem z16_20_20_ok : Q.Covered grid (book g offers) (16,20,20) cube :=
  (Q.Covered.free z16_20_20_)
theorem z16_20_21_ok : Q.Covered grid (book g offers) (16,20,21) cube :=
  (Q.Covered.free z16_20_21_)
theorem z16_20_22_ok : Q.Covered grid (book g offers) (16,20,22) cube :=
  (Q.Covered.free z16_20_22_)
def z16_20_23_rc : List Claim := [⟨19,⟨8108125,8611250,-6485547904469234223,1601308074094483200,10900000000000000000000000,100223,9415024321783,100223,9415024321783,0,⟨119302832943782,116756628518552,122040850448515,119603470254393,122903958843554,120398804565209,125687393319057,123280441940326⟩⟩⟩,⟨2,⟨8108125,8611250,-101509098922562151457,25063008105566828800,20437500000000000000000,127804,11892675701624,0,0,0,⟨119302832943782,116756628518552,122040850448515,119603470254393,122903958843554,120398804565209,125687393319057,123280441940326⟩⟩⟩]
theorem z16_20_23_rh : LJ.Edge.check grid offers (16,20,23) (chop cube 2 Cell.right) z16_20_23_rb z16_20_23_rc = true := by decide +kernel
theorem z16_20_23_ok : Q.Covered grid (book g offers) (16,20,23) cube :=
  (Q.Covered.split 2 (Q.Covered.free z16_20_23_l) (Q.Covered.charge z16_20_23_r (funded g offers_ready z16_20_23_rc z16_20_23_rh)))
theorem z16_20_24_ok : Q.Covered grid (book g offers) (16,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_20_24_ll) (Q.Covered.free z16_20_24_lr)) (Q.Covered.split 2 (Q.Covered.free z16_20_24_rl) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_20_24_rrll) (Q.Covered.split 2 (Q.Covered.free z16_20_24_rrlrl) (Q.Covered.free z16_20_24_rrlrr))) (Q.Covered.split 2 (Q.Covered.free z16_20_24_rrrl) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z16_20_24_rrrrll) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z16_20_24_rrrrlrll) (Q.Covered.free z16_20_24_rrrrlrlr)) (Q.Covered.split 2 (Q.Covered.free z16_20_24_rrrrlrrl) (Q.Covered.free z16_20_24_rrrrlrrr)))) (Q.Covered.free z16_20_24_rrrrr))))))
theorem z16_21_21_ok : Q.Covered grid (book g offers) (16,21,21) cube :=
  (Q.Covered.free z16_21_21_)
theorem z16_21_22_ok : Q.Covered grid (book g offers) (16,21,22) cube :=
  (Q.Covered.free z16_21_22_)
theorem z16_21_23_ok : Q.Covered grid (book g offers) (16,21,23) cube :=
  (Q.Covered.free z16_21_23_)
def keys048 : List Index := [(13,21,22),(13,21,23),(13,21,24),(13,22,22),(13,22,23),(13,22,24),(13,23,23),(13,23,24),(14,14,14),(14,14,15),(14,14,16),(14,14,17),(14,14,18),(14,14,19),(14,14,20),(14,14,21),(14,14,22),(14,14,23),(14,14,24),(14,15,15),(14,15,16),(14,15,17),(14,15,18),(14,15,19),(14,15,20),(14,15,21),(14,15,22),(14,15,23),(14,15,24),(14,16,16),(14,16,17),(14,16,18),(14,16,19),(14,16,20),(14,16,21),(14,16,22),(14,16,23),(14,16,24),(14,17,17),(14,17,18),(14,17,19),(14,17,20),(14,17,21),(14,17,22),(14,17,23),(14,17,24),(14,18,18),(14,18,19),(14,18,20),(14,18,21),(14,18,22),(14,18,23),(14,18,24),(14,19,19),(14,19,20),(14,19,21),(14,19,22),(14,19,23),(14,19,24),(14,20,20),(14,20,21),(14,20,22),(14,20,23),(14,20,24),(14,21,21),(14,21,22),(14,21,23),(14,21,24),(14,22,22),(14,22,23),(14,22,24),(14,23,23),(14,23,24),(15,15,15),(15,15,16),(15,15,17),(15,15,18),(15,15,19),(15,15,20),(15,15,21),(15,15,22),(15,15,23),(15,15,24),(15,16,16),(15,16,17),(15,16,18),(15,16,19),(15,16,20),(15,16,21),(15,16,22),(15,16,23),(15,16,24),(15,17,17),(15,17,18),(15,17,19),(15,17,20),(15,17,21),(15,17,22),(15,17,23),(15,17,24),(15,18,18),(15,18,19),(15,18,20),(15,18,21),(15,18,22),(15,18,23),(15,18,24),(15,19,19),(15,19,20),(15,19,21),(15,19,22),(15,19,23),(15,19,24),(15,20,20),(15,20,21),(15,20,22),(15,20,23),(15,20,24),(15,21,21),(15,21,22),(15,21,23),(15,21,24),(15,22,22),(15,22,23),(15,22,24),(15,23,23),(15,23,24),(16,16,16),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,17,17),(16,17,18),(16,17,19),(16,17,20),(16,17,21),(16,17,22),(16,17,23),(16,17,24),(16,18,18),(16,18,19),(16,18,20),(16,18,21),(16,18,22),(16,18,23),(16,18,24),(16,19,19),(16,19,20),(16,19,21),(16,19,22),(16,19,23),(16,19,24),(16,20,20),(16,20,21),(16,20,22),(16,20,23),(16,20,24),(16,21,21),(16,21,22),(16,21,23)]
theorem ok048 : ∀ r ∈ keys048, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z13_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z13_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z13_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z13_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z13_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z13_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z13_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z13_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_14_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_15_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_16_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_17_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_18_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_19_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_20_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_21_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_22_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_14_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_15_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_16_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_17_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_18_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_19_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_20_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_21_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_22_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_15_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_16_16_ok g,
  List.forall_mem_cons.mpr ⟨z14_16_17_ok g,
  List.forall_mem_cons.mpr ⟨z14_16_18_ok g,
  List.forall_mem_cons.mpr ⟨z14_16_19_ok g,
  List.forall_mem_cons.mpr ⟨z14_16_20_ok g,
  List.forall_mem_cons.mpr ⟨z14_16_21_ok g,
  List.forall_mem_cons.mpr ⟨z14_16_22_ok g,
  List.forall_mem_cons.mpr ⟨z14_16_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_16_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_17_17_ok g,
  List.forall_mem_cons.mpr ⟨z14_17_18_ok g,
  List.forall_mem_cons.mpr ⟨z14_17_19_ok g,
  List.forall_mem_cons.mpr ⟨z14_17_20_ok g,
  List.forall_mem_cons.mpr ⟨z14_17_21_ok g,
  List.forall_mem_cons.mpr ⟨z14_17_22_ok g,
  List.forall_mem_cons.mpr ⟨z14_17_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_17_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_18_18_ok g,
  List.forall_mem_cons.mpr ⟨z14_18_19_ok g,
  List.forall_mem_cons.mpr ⟨z14_18_20_ok g,
  List.forall_mem_cons.mpr ⟨z14_18_21_ok g,
  List.forall_mem_cons.mpr ⟨z14_18_22_ok g,
  List.forall_mem_cons.mpr ⟨z14_18_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_18_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z14_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z14_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z14_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z14_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z14_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z14_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z14_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z14_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z14_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z14_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z14_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z14_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_15_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_16_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_17_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_18_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_19_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_20_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_21_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_22_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_23_ok g,
  List.forall_mem_cons.mpr ⟨z15_15_24_ok g,
  List.forall_mem_cons.mpr ⟨z15_16_16_ok g,
  List.forall_mem_cons.mpr ⟨z15_16_17_ok g,
  List.forall_mem_cons.mpr ⟨z15_16_18_ok g,
  List.forall_mem_cons.mpr ⟨z15_16_19_ok g,
  List.forall_mem_cons.mpr ⟨z15_16_20_ok g,
  List.forall_mem_cons.mpr ⟨z15_16_21_ok g,
  List.forall_mem_cons.mpr ⟨z15_16_22_ok g,
  List.forall_mem_cons.mpr ⟨z15_16_23_ok g,
  List.forall_mem_cons.mpr ⟨z15_16_24_ok g,
  List.forall_mem_cons.mpr ⟨z15_17_17_ok g,
  List.forall_mem_cons.mpr ⟨z15_17_18_ok g,
  List.forall_mem_cons.mpr ⟨z15_17_19_ok g,
  List.forall_mem_cons.mpr ⟨z15_17_20_ok g,
  List.forall_mem_cons.mpr ⟨z15_17_21_ok g,
  List.forall_mem_cons.mpr ⟨z15_17_22_ok g,
  List.forall_mem_cons.mpr ⟨z15_17_23_ok g,
  List.forall_mem_cons.mpr ⟨z15_17_24_ok g,
  List.forall_mem_cons.mpr ⟨z15_18_18_ok g,
  List.forall_mem_cons.mpr ⟨z15_18_19_ok g,
  List.forall_mem_cons.mpr ⟨z15_18_20_ok g,
  List.forall_mem_cons.mpr ⟨z15_18_21_ok g,
  List.forall_mem_cons.mpr ⟨z15_18_22_ok g,
  List.forall_mem_cons.mpr ⟨z15_18_23_ok g,
  List.forall_mem_cons.mpr ⟨z15_18_24_ok g,
  List.forall_mem_cons.mpr ⟨z15_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z15_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z15_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z15_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z15_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z15_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z15_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z15_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z15_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z15_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z15_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z15_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z15_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z15_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z15_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z15_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z15_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z15_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z15_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z15_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z16_16_16_ok g,
  List.forall_mem_cons.mpr ⟨z16_16_17_ok g,
  List.forall_mem_cons.mpr ⟨z16_16_18_ok g,
  List.forall_mem_cons.mpr ⟨z16_16_19_ok g,
  List.forall_mem_cons.mpr ⟨z16_16_20_ok g,
  List.forall_mem_cons.mpr ⟨z16_16_21_ok g,
  List.forall_mem_cons.mpr ⟨z16_16_22_ok g,
  List.forall_mem_cons.mpr ⟨z16_16_23_ok g,
  List.forall_mem_cons.mpr ⟨z16_16_24_ok g,
  List.forall_mem_cons.mpr ⟨z16_17_17_ok g,
  List.forall_mem_cons.mpr ⟨z16_17_18_ok g,
  List.forall_mem_cons.mpr ⟨z16_17_19_ok g,
  List.forall_mem_cons.mpr ⟨z16_17_20_ok g,
  List.forall_mem_cons.mpr ⟨z16_17_21_ok g,
  List.forall_mem_cons.mpr ⟨z16_17_22_ok g,
  List.forall_mem_cons.mpr ⟨z16_17_23_ok g,
  List.forall_mem_cons.mpr ⟨z16_17_24_ok g,
  List.forall_mem_cons.mpr ⟨z16_18_18_ok g,
  List.forall_mem_cons.mpr ⟨z16_18_19_ok g,
  List.forall_mem_cons.mpr ⟨z16_18_20_ok g,
  List.forall_mem_cons.mpr ⟨z16_18_21_ok g,
  List.forall_mem_cons.mpr ⟨z16_18_22_ok g,
  List.forall_mem_cons.mpr ⟨z16_18_23_ok g,
  List.forall_mem_cons.mpr ⟨z16_18_24_ok g,
  List.forall_mem_cons.mpr ⟨z16_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z16_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z16_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z16_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z16_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z16_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z16_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z16_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z16_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z16_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z16_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z16_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z16_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z16_21_23_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
