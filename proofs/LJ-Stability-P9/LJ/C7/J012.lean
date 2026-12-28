import LJ.C7.Offers
import LJ.C7.F026
import LJ.C7.F027
import LJ.C7.F028
import LJ.C7.F029
import LJ.C7.F030

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
def z3_8_23_rlrc : List Claim := [⟨16,⟨32432500,33438750,-48851718845565713833,12061687458493907200,27250000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨32432500,33438750,-217187159138782464751,53624390204398278400,163500000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨2,⟨32432500,33438750,-42953326156533374519,10605350387786489600,5450000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z3_8_23_rlrh : LJ.Edge.check grid offers (3,8,23) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) z3_8_23_rlrb z3_8_23_rlrc = true := by decide +kernel
theorem z3_8_23_ok : Q.Covered grid (book g offers) (3,8,23) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z3_8_23_lllll) (Q.Covered.free z3_8_23_llllr)) (Q.Covered.free z3_8_23_lllr)) (Q.Covered.free z3_8_23_llr)) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z3_8_23_lrlll) (Q.Covered.free z3_8_23_lrllr)) (Q.Covered.free z3_8_23_lrlr)) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrll) (Q.Covered.free z3_8_23_lrrlr)) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrll) (Q.Covered.free z3_8_23_lrrrlr)) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrll) (Q.Covered.free z3_8_23_lrrrrlr)) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrll) (Q.Covered.free z3_8_23_lrrrrrlr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrlllllllll) (Q.Covered.free z3_8_23_lrrrrrrllllllllr)) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrlllllllrll) (Q.Covered.free z3_8_23_lrrrrrrlllllllrlr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrlllllllrrlll) (Q.Covered.free z3_8_23_lrrrrrrlllllllrrllr)) (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrlllllllrrlrl) (Q.Covered.free z3_8_23_lrrrrrrlllllllrrlrr))) (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrlllllllrrrl) (Q.Covered.free z3_8_23_lrrrrrrlllllllrrrr))))) (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrllllllrl) (Q.Covered.free z3_8_23_lrrrrrrllllllrr))) (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrlllllrl) (Q.Covered.free z3_8_23_lrrrrrrlllllrr))) (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrllllrl) (Q.Covered.free z3_8_23_lrrrrrrllllrr))) (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrlllrl) (Q.Covered.free z3_8_23_lrrrrrrlllrr))) (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrllrl) (Q.Covered.free z3_8_23_lrrrrrrllrr))) (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrlrl) (Q.Covered.free z3_8_23_lrrrrrrlrr))) (Q.Covered.split 1 (Q.Covered.free z3_8_23_lrrrrrrrl) (Q.Covered.free z3_8_23_lrrrrrrrr))))))))) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_8_23_rll) (Q.Covered.charge z3_8_23_rlr (funded g offers_ready z3_8_23_rlrc z3_8_23_rlrh))) (Q.Covered.free z3_8_23_rr)))
theorem z3_8_24_ok : Q.Covered grid (book g offers) (3,8,24) cube :=
  (Q.Covered.free z3_8_24_)
theorem z3_9_9_ok : Q.Covered grid (book g offers) (3,9,9) cube :=
  (Q.Covered.free z3_9_9_)
theorem z3_9_10_ok : Q.Covered grid (book g offers) (3,9,10) cube :=
  (Q.Covered.free z3_9_10_)
theorem z3_9_11_ok : Q.Covered grid (book g offers) (3,9,11) cube :=
  (Q.Covered.free z3_9_11_)
theorem z3_9_12_ok : Q.Covered grid (book g offers) (3,9,12) cube :=
  (Q.Covered.free z3_9_12_)
theorem z3_9_13_ok : Q.Covered grid (book g offers) (3,9,13) cube :=
  (Q.Covered.free z3_9_13_)
theorem z3_9_14_ok : Q.Covered grid (book g offers) (3,9,14) cube :=
  (Q.Covered.free z3_9_14_)
theorem z3_9_15_ok : Q.Covered grid (book g offers) (3,9,15) cube :=
  (Q.Covered.free z3_9_15_)
theorem z3_9_16_ok : Q.Covered grid (book g offers) (3,9,16) cube :=
  (Q.Covered.free z3_9_16_)
theorem z3_9_17_ok : Q.Covered grid (book g offers) (3,9,17) cube :=
  (Q.Covered.free z3_9_17_)
theorem z3_9_18_ok : Q.Covered grid (book g offers) (3,9,18) cube :=
  (Q.Covered.free z3_9_18_)
theorem z3_9_19_ok : Q.Covered grid (book g offers) (3,9,19) cube :=
  (Q.Covered.free z3_9_19_)
theorem z3_9_20_ok : Q.Covered grid (book g offers) (3,9,20) cube :=
  (Q.Covered.free z3_9_20_)
theorem z3_9_21_ok : Q.Covered grid (book g offers) (3,9,21) cube :=
  (Q.Covered.free z3_9_21_)
theorem z3_9_22_ok : Q.Covered grid (book g offers) (3,9,22) cube :=
  (Q.Covered.free z3_9_22_)
theorem z3_9_23_ok : Q.Covered grid (book g offers) (3,9,23) cube :=
  (Q.Covered.free z3_9_23_)
theorem z3_9_24_ok : Q.Covered grid (book g offers) (3,9,24) cube :=
  (Q.Covered.free z3_9_24_)
theorem z3_10_10_ok : Q.Covered grid (book g offers) (3,10,10) cube :=
  (Q.Covered.free z3_10_10_)
theorem z3_10_11_ok : Q.Covered grid (book g offers) (3,10,11) cube :=
  (Q.Covered.free z3_10_11_)
theorem z3_10_12_ok : Q.Covered grid (book g offers) (3,10,12) cube :=
  (Q.Covered.free z3_10_12_)
theorem z3_10_13_ok : Q.Covered grid (book g offers) (3,10,13) cube :=
  (Q.Covered.free z3_10_13_)
theorem z3_10_14_ok : Q.Covered grid (book g offers) (3,10,14) cube :=
  (Q.Covered.free z3_10_14_)
theorem z3_10_15_ok : Q.Covered grid (book g offers) (3,10,15) cube :=
  (Q.Covered.free z3_10_15_)
theorem z3_10_16_ok : Q.Covered grid (book g offers) (3,10,16) cube :=
  (Q.Covered.free z3_10_16_)
theorem z3_10_17_ok : Q.Covered grid (book g offers) (3,10,17) cube :=
  (Q.Covered.free z3_10_17_)
theorem z3_10_18_ok : Q.Covered grid (book g offers) (3,10,18) cube :=
  (Q.Covered.free z3_10_18_)
theorem z3_10_19_ok : Q.Covered grid (book g offers) (3,10,19) cube :=
  (Q.Covered.free z3_10_19_)
theorem z3_10_20_ok : Q.Covered grid (book g offers) (3,10,20) cube :=
  (Q.Covered.free z3_10_20_)
theorem z3_10_21_ok : Q.Covered grid (book g offers) (3,10,21) cube :=
  (Q.Covered.free z3_10_21_)
theorem z3_10_22_ok : Q.Covered grid (book g offers) (3,10,22) cube :=
  (Q.Covered.free z3_10_22_)
theorem z3_10_23_ok : Q.Covered grid (book g offers) (3,10,23) cube :=
  (Q.Covered.free z3_10_23_)
theorem z3_10_24_ok : Q.Covered grid (book g offers) (3,10,24) cube :=
  (Q.Covered.free z3_10_24_)
theorem z3_11_11_ok : Q.Covered grid (book g offers) (3,11,11) cube :=
  (Q.Covered.free z3_11_11_)
theorem z3_11_12_ok : Q.Covered grid (book g offers) (3,11,12) cube :=
  (Q.Covered.free z3_11_12_)
theorem z3_11_13_ok : Q.Covered grid (book g offers) (3,11,13) cube :=
  (Q.Covered.free z3_11_13_)
theorem z3_11_14_ok : Q.Covered grid (book g offers) (3,11,14) cube :=
  (Q.Covered.free z3_11_14_)
theorem z3_11_15_ok : Q.Covered grid (book g offers) (3,11,15) cube :=
  (Q.Covered.free z3_11_15_)
theorem z3_11_16_ok : Q.Covered grid (book g offers) (3,11,16) cube :=
  (Q.Covered.free z3_11_16_)
theorem z3_11_17_ok : Q.Covered grid (book g offers) (3,11,17) cube :=
  (Q.Covered.free z3_11_17_)
theorem z3_11_18_ok : Q.Covered grid (book g offers) (3,11,18) cube :=
  (Q.Covered.free z3_11_18_)
theorem z3_11_19_ok : Q.Covered grid (book g offers) (3,11,19) cube :=
  (Q.Covered.free z3_11_19_)
theorem z3_11_20_ok : Q.Covered grid (book g offers) (3,11,20) cube :=
  (Q.Covered.free z3_11_20_)
theorem z3_11_21_ok : Q.Covered grid (book g offers) (3,11,21) cube :=
  (Q.Covered.free z3_11_21_)
theorem z3_11_22_ok : Q.Covered grid (book g offers) (3,11,22) cube :=
  (Q.Covered.free z3_11_22_)
def z3_11_23_rlc : List Claim := [⟨16,⟨16216250,17222500,-48851718845565713833,12061687458493907200,27250000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨16216250,17222500,-217187159138782464751,53624390204398278400,163500000000000000000000000,512192,31810088147201,512192,31810088147201,0,⟨34174576490286,23553998710529,39458362100869,30800516366186,38998678339550,30083320025443,43784274083609,36132769826478⟩⟩⟩,⟨0,⟨16216250,17222500,-6485547904469234223,1601308074094483200,10900000000000000000000000,145214,13415910366164,145214,13415910366164,0,⟨34174576490286,23553998710529,39458362100869,30800516366186,38998678339550,30083320025443,43784274083609,36132769826478⟩⟩⟩,⟨1,⟨16216250,17222500,-42953326156533374519,10605350387786489600,5450000000000000000000,381168,28949239555887,0,0,0,⟨34174576490286,23553998710529,39458362100869,30800516366186,38998678339550,30083320025443,43784274083609,36132769826478⟩⟩⟩]
theorem z3_11_23_rlh : LJ.Edge.check grid offers (3,11,23) (chop (chop cube 2 Cell.right) 1 Cell.left) z3_11_23_rlb z3_11_23_rlc = true := by decide +kernel
theorem z3_11_23_ok : Q.Covered grid (book g offers) (3,11,23) cube :=
  (Q.Covered.split 2 (Q.Covered.free z3_11_23_l) (Q.Covered.split 1 (Q.Covered.charge z3_11_23_rl (funded g offers_ready z3_11_23_rlc z3_11_23_rlh)) (Q.Covered.free z3_11_23_rr)))
def z3_11_24_lrlc : List Claim := [⟨16,⟨162465800697930,170108662969155,-1569332876551939603619,364650779016856792400,6337500000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨162465800697930,170108662969155,15492421482489440119,-3351524387774892400,12675000000000000000000000,511528,31807730825039,511528,31807730825039,0,⟨20398905142751,18621101409436,31602038894797,28837813627387,26026792388210,23738544448126,35682490717960,32581375394908⟩⟩⟩,⟨0,⟨162465800697930,170108662969155,462627910781359287,-100081754630905200,845000000000000000000000,116324,10870308441449,116324,10870308441449,0,⟨20398905142751,18621101409436,31602038894797,28837813627387,26026792388210,23738544448126,35682490717960,32581375394908⟩⟩⟩,⟨1,⟨162465800697930,170108662969155,25579341895480323619,-5355532377386080000,5070000000000000000000,393158,29405881699028,0,0,0,⟨20398905142751,18621101409436,31602038894797,28837813627387,26026792388210,23738544448126,35682490717960,32581375394908⟩⟩⟩]
theorem z3_11_24_lrlh : LJ.Edge.check grid offers (3,11,24) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) z3_11_24_lrlb z3_11_24_lrlc = true := by decide +kernel
def z3_11_24_lrrrlc : List Claim := [⟨16,⟨663239797483080,686940025239390,-1569332876551939603619,364650779016856792400,6337500000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨663239797483080,686940025239390,15492421482489440119,-3351524387774892400,12675000000000000000000000,512165,31809994747660,512165,31809994747660,0,⟨24354344131374,23104288336514,28837813627387,27349832155551,28574920942121,27109227459895,32581375394908,30912852549246⟩⟩⟩,⟨0,⟨663239797483080,686940025239390,462627910781359287,-100081754630905200,845000000000000000000000,115049,10755945953197,115049,10755945953197,0,⟨24354344131374,23104288336514,28837813627387,27349832155551,28574920942121,27109227459895,32581375394908,30912852549246⟩⟩⟩,⟨1,⟨663239797483080,686940025239390,25579341895480323619,-5355532377386080000,5070000000000000000000,393306,29411282413220,0,0,0,⟨24354344131374,23104288336514,28837813627387,27349832155551,28574920942121,27109227459895,32581375394908,30912852549246⟩⟩⟩]
theorem z3_11_24_lrrrlh : LJ.Edge.check grid offers (3,11,24) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) z3_11_24_lrrrlb z3_11_24_lrrrlc = true := by decide +kernel
theorem z3_11_24_ok : Q.Covered grid (book g offers) (3,11,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_11_24_ll) (Q.Covered.split 2 (Q.Covered.charge z3_11_24_lrl (funded g offers_ready z3_11_24_lrlc z3_11_24_lrlh)) (Q.Covered.split 1 (Q.Covered.free z3_11_24_lrrl) (Q.Covered.split 2 (Q.Covered.charge z3_11_24_lrrrl (funded g offers_ready z3_11_24_lrrrlc z3_11_24_lrrrlh)) (Q.Covered.free z3_11_24_lrrrr))))) (Q.Covered.free z3_11_24_r))
theorem z3_12_12_ok : Q.Covered grid (book g offers) (3,12,12) cube :=
  (Q.Covered.free z3_12_12_)
theorem z3_12_13_ok : Q.Covered grid (book g offers) (3,12,13) cube :=
  (Q.Covered.free z3_12_13_)
theorem z3_12_14_ok : Q.Covered grid (book g offers) (3,12,14) cube :=
  (Q.Covered.free z3_12_14_)
theorem z3_12_15_ok : Q.Covered grid (book g offers) (3,12,15) cube :=
  (Q.Covered.free z3_12_15_)
theorem z3_12_16_ok : Q.Covered grid (book g offers) (3,12,16) cube :=
  (Q.Covered.free z3_12_16_)
theorem z3_12_17_ok : Q.Covered grid (book g offers) (3,12,17) cube :=
  (Q.Covered.free z3_12_17_)
theorem z3_12_18_ok : Q.Covered grid (book g offers) (3,12,18) cube :=
  (Q.Covered.free z3_12_18_)
theorem z3_12_19_ok : Q.Covered grid (book g offers) (3,12,19) cube :=
  (Q.Covered.free z3_12_19_)
theorem z3_12_20_ok : Q.Covered grid (book g offers) (3,12,20) cube :=
  (Q.Covered.free z3_12_20_)
theorem z3_12_21_ok : Q.Covered grid (book g offers) (3,12,21) cube :=
  (Q.Covered.free z3_12_21_)
theorem z3_12_22_ok : Q.Covered grid (book g offers) (3,12,22) cube :=
  (Q.Covered.free z3_12_22_)
theorem z3_12_23_ok : Q.Covered grid (book g offers) (3,12,23) cube :=
  (Q.Covered.free z3_12_23_)
def z3_12_24_lrlrlc : List Claim := [⟨16,⟨702908947116750,725015451733500,-1569332876551939603619,364650779016856792400,6337500000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨702908947116750,725015451733500,15492421482489440119,-3351524387774892400,12675000000000000000000000,511102,31806152157500,511102,31806152157500,0,⟨30284432610000,28878764192575,33684119802350,32121208176216,34147191887886,32555669920635,37269669770639,35540742201737⟩⟩⟩,⟨0,⟨702908947116750,725015451733500,462627910781359287,-100081754630905200,845000000000000000000000,117079,10937954305933,117079,10937954305933,0,⟨30284432610000,28878764192575,33684119802350,32121208176216,34147191887886,32555669920635,37269669770639,35540742201737⟩⟩⟩,⟨1,⟨702908947116750,725015451733500,25579341895480323619,-5355532377386080000,5070000000000000000000,393046,29401790828792,0,0,0,⟨30284432610000,28878764192575,33684119802350,32121208176216,34147191887886,32555669920635,37269669770639,35540742201737⟩⟩⟩]
theorem z3_12_24_lrlrlh : LJ.Edge.check grid offers (3,12,24) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) z3_12_24_lrlrlb z3_12_24_lrlrlc = true := by decide +kernel
def z3_12_24_lrrllrllc : List Claim := [⟨16,⟨5701567064078400,5798471065323000,-1569332876551939603619,364650779016856792400,6337500000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨5701567064078400,5798471065323000,15492421482489440119,-3351524387774892400,12675000000000000000000000,511739,31808493559614,511739,31808493559614,0,⟨30783503496956,30004754052245,32381538630849,31563817677125,32555669920635,31729615264819,34090783584103,33228335649979⟩⟩⟩,⟨0,⟨5701567064078400,5798471065323000,462627910781359287,-100081754630905200,845000000000000000000000,115922,10834267664578,115922,10834267664578,0,⟨30783503496956,30004754052245,32381538630849,31563817677125,32555669920635,31729615264819,34090783584103,33228335649979⟩⟩⟩,⟨1,⟨5701567064078400,5798471065323000,25579341895480323619,-5355532377386080000,5070000000000000000000,393210,29407779906150,0,0,0,⟨30783503496956,30004754052245,32381538630849,31563817677125,32555669920635,31729615264819,34090783584103,33228335649979⟩⟩⟩]
theorem z3_12_24_lrrllrllh : LJ.Edge.check grid offers (3,12,24) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) z3_12_24_lrrllrllb z3_12_24_lrrllrllc = true := by decide +kernel
def z3_12_24_lrrllrlrc : List Claim := [⟨16,⟨5726143274751600,5828610952194000,-6413060653895203453040899222707382233149,1570768966055475914714747150782534400000,50820398720666156400000000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨4,⟨5726143274751600,5828610952194000,1834067652591205337137578561681026601933454363198106933,-381536284799403432914765943586793276621109125792000000,433583725265760835723970852076749591490000000000000000000,394580,29457533093427,0,0,0,⟨30004754052245,29205014225657,31563817677125,30724047981076,31729615264819,30881222049766,33228335649979,32342586922043⟩⟩⟩]
theorem z3_12_24_lrrllrlrh : LJ.Edge.check grid offers (3,12,24) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) z3_12_24_lrrllrlrb z3_12_24_lrrllrlrc = true := by decide +kernel
def z3_12_24_rllrllc : List Claim := [⟨16,⟨1459505707317600,1513537115831250,7265781720086961431,-1467649381661297600,26250000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨4,⟨1459505707317600,1513537115831250,12864102096854655257,-2598480413453787200,5250000000000000000000,401443,29699284276738,0,0,0,⟨28737199152747,27826065900776,31296214200457,30301082029947,31797268954563,30789359639136,34205288517489,33122909321332⟩⟩⟩]
theorem z3_12_24_rllrllh : LJ.Edge.check grid offers (3,12,24) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.left) z3_12_24_rllrllb z3_12_24_rllrllc = true := by decide +kernel
def z3_12_24_rllrlrlc : List Claim := [⟨16,⟨2932491736299900,3036596230593750,7265781720086961431,-1467649381661297600,26250000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨4,⟨2932491736299900,3036596230593750,12864102096854655257,-2598480413453787200,5250000000000000000000,401935,29716133968474,0,0,0,⟨27826065900776,27358988465255,30301082029947,29790854045414,30789359639136,30272674225719,33122909321332,32568019665760⟩⟩⟩]
theorem z3_12_24_rllrlrlh : LJ.Edge.check grid offers (3,12,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) z3_12_24_rllrlrlb z3_12_24_rllrlrlc = true := by decide +kernel
def z3_12_24_rllrlrrc : List Claim := [⟨16,⟨2939231897132250,3046118229525000,7265781720086961431,-1467649381661297600,26250000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨4,⟨2939231897132250,3046118229525000,12864102096854655257,-2598480413453787200,5250000000000000000000,402748,29743835537052,0,0,0,⟨27358988465255,26883706883959,29790854045414,29271600137641,30272674225719,29746915509281,32568019665760,32003367626055⟩⟩⟩]
theorem z3_12_24_rllrlrrh : LJ.Edge.check grid offers (3,12,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) z3_12_24_rllrlrrb z3_12_24_rllrlrrc = true := by decide +kernel
theorem z3_12_24_ok : Q.Covered grid (book g offers) (3,12,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_12_24_ll) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_12_24_lrll) (Q.Covered.split 1 (Q.Covered.charge z3_12_24_lrlrl (funded g offers_ready z3_12_24_lrlrlc z3_12_24_lrlrlh)) (Q.Covered.free z3_12_24_lrlrr))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z3_12_24_lrrlll) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z3_12_24_lrrllrll (funded g offers_ready z3_12_24_lrrllrllc z3_12_24_lrrllrllh)) (Q.Covered.charge z3_12_24_lrrllrlr (funded g offers_ready z3_12_24_lrrllrlrc z3_12_24_lrrllrlrh))) (Q.Covered.free z3_12_24_lrrllrr))) (Q.Covered.free z3_12_24_lrrlr)) (Q.Covered.free z3_12_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_12_24_rlll) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z3_12_24_rllrll (funded g offers_ready z3_12_24_rllrllc z3_12_24_rllrllh)) (Q.Covered.split 2 (Q.Covered.charge z3_12_24_rllrlrl (funded g offers_ready z3_12_24_rllrlrlc z3_12_24_rllrlrlh)) (Q.Covered.charge z3_12_24_rllrlrr (funded g offers_ready z3_12_24_rllrlrrc z3_12_24_rllrlrrh)))) (Q.Covered.free z3_12_24_rllrr))) (Q.Covered.free z3_12_24_rlr)) (Q.Covered.free z3_12_24_rr)))
theorem z3_13_13_ok : Q.Covered grid (book g offers) (3,13,13) cube :=
  (Q.Covered.free z3_13_13_)
theorem z3_13_14_ok : Q.Covered grid (book g offers) (3,13,14) cube :=
  (Q.Covered.free z3_13_14_)
theorem z3_13_15_ok : Q.Covered grid (book g offers) (3,13,15) cube :=
  (Q.Covered.free z3_13_15_)
theorem z3_13_16_ok : Q.Covered grid (book g offers) (3,13,16) cube :=
  (Q.Covered.free z3_13_16_)
theorem z3_13_17_ok : Q.Covered grid (book g offers) (3,13,17) cube :=
  (Q.Covered.free z3_13_17_)
theorem z3_13_18_ok : Q.Covered grid (book g offers) (3,13,18) cube :=
  (Q.Covered.free z3_13_18_)
theorem z3_13_19_ok : Q.Covered grid (book g offers) (3,13,19) cube :=
  (Q.Covered.free z3_13_19_)
theorem z3_13_20_ok : Q.Covered grid (book g offers) (3,13,20) cube :=
  (Q.Covered.free z3_13_20_)
theorem z3_13_21_ok : Q.Covered grid (book g offers) (3,13,21) cube :=
  (Q.Covered.free z3_13_21_)
theorem z3_13_22_ok : Q.Covered grid (book g offers) (3,13,22) cube :=
  (Q.Covered.free z3_13_22_)
theorem z3_13_23_ok : Q.Covered grid (book g offers) (3,13,23) cube :=
  (Q.Covered.free z3_13_23_)
def z3_13_24_rllllc : List Claim := [⟨16,⟨763942474444560,790986079564155,7265781720086961431,-1467649381661297600,26250000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨4,⟨763942474444560,790986079564155,12864102096854655257,-2598480413453787200,5250000000000000000000,401484,29700690882991,0,0,0,⟨31332643215074,30341076628342,33346901186969,32290660663466,34189623378111,33105711889662,36107412593665,34965652553521⟩⟩⟩]
theorem z3_13_24_rllllh : LJ.Edge.check grid offers (3,13,24) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z3_13_24_rllllb z3_13_24_rllllc = true := by decide +kernel
def z3_13_24_rlllrlc : List Claim := [⟨16,⟨1536189110282190,1587470800085025,7265781720086961431,-1467649381661297600,26250000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨4,⟨1536189110282190,1587470800085025,12864102096854655257,-2598480413453787200,5250000000000000000000,401914,29715416093229,0,0,0,⟨30341076628342,29832739008677,32290660663466,31749100683128,33105711889662,32550009955339,34965652553521,34380276366718⟩⟩⟩]
theorem z3_13_24_rlllrlh : LJ.Edge.check grid offers (3,13,24) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) z3_13_24_rlllrlb z3_13_24_rlllrlc = true := by decide +kernel
def z3_13_24_rlllrrc : List Claim := [⟨16,⟨1540341190978725,1592969441041740,7265781720086961431,-1467649381661297600,26250000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨4,⟨1540341190978725,1592969441041740,12864102096854655257,-2598480413453787200,5250000000000000000000,402790,29745261821978,0,0,0,⟨29832739008677,29315455157099,31749100683128,31197963518981,32550009955339,31984511467754,34380276366718,33784571674018⟩⟩⟩]
theorem z3_13_24_rlllrrh : LJ.Edge.check grid offers (3,13,24) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) z3_13_24_rlllrrb z3_13_24_rlllrrc = true := by decide +kernel
theorem z3_13_24_ok : Q.Covered grid (book g offers) (3,13,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z3_13_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z3_13_24_rllll (funded g offers_ready z3_13_24_rllllc z3_13_24_rllllh)) (Q.Covered.split 2 (Q.Covered.charge z3_13_24_rlllrl (funded g offers_ready z3_13_24_rlllrlc z3_13_24_rlllrlh)) (Q.Covered.charge z3_13_24_rlllrr (funded g offers_ready z3_13_24_rlllrrc z3_13_24_rlllrrh)))) (Q.Covered.free z3_13_24_rllr)) (Q.Covered.free z3_13_24_rlr)) (Q.Covered.free z3_13_24_rr)))
theorem z3_14_14_ok : Q.Covered grid (book g offers) (3,14,14) cube :=
  (Q.Covered.free z3_14_14_)
theorem z3_14_15_ok : Q.Covered grid (book g offers) (3,14,15) cube :=
  (Q.Covered.free z3_14_15_)
theorem z3_14_16_ok : Q.Covered grid (book g offers) (3,14,16) cube :=
  (Q.Covered.free z3_14_16_)
theorem z3_14_17_ok : Q.Covered grid (book g offers) (3,14,17) cube :=
  (Q.Covered.free z3_14_17_)
theorem z3_14_18_ok : Q.Covered grid (book g offers) (3,14,18) cube :=
  (Q.Covered.free z3_14_18_)
theorem z3_14_19_ok : Q.Covered grid (book g offers) (3,14,19) cube :=
  (Q.Covered.free z3_14_19_)
theorem z3_14_20_ok : Q.Covered grid (book g offers) (3,14,20) cube :=
  (Q.Covered.free z3_14_20_)
theorem z3_14_21_ok : Q.Covered grid (book g offers) (3,14,21) cube :=
  (Q.Covered.free z3_14_21_)
theorem z3_14_22_ok : Q.Covered grid (book g offers) (3,14,22) cube :=
  (Q.Covered.free z3_14_22_)
theorem z3_14_23_ok : Q.Covered grid (book g offers) (3,14,23) cube :=
  (Q.Covered.free z3_14_23_)
theorem z3_14_24_ok : Q.Covered grid (book g offers) (3,14,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z3_14_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_14_24_rll) (Q.Covered.free z3_14_24_rlr)) (Q.Covered.free z3_14_24_rr)))
theorem z3_15_15_ok : Q.Covered grid (book g offers) (3,15,15) cube :=
  (Q.Covered.free z3_15_15_)
theorem z3_15_16_ok : Q.Covered grid (book g offers) (3,15,16) cube :=
  (Q.Covered.free z3_15_16_)
theorem z3_15_17_ok : Q.Covered grid (book g offers) (3,15,17) cube :=
  (Q.Covered.free z3_15_17_)
theorem z3_15_18_ok : Q.Covered grid (book g offers) (3,15,18) cube :=
  (Q.Covered.free z3_15_18_)
theorem z3_15_19_ok : Q.Covered grid (book g offers) (3,15,19) cube :=
  (Q.Covered.free z3_15_19_)
theorem z3_15_20_ok : Q.Covered grid (book g offers) (3,15,20) cube :=
  (Q.Covered.free z3_15_20_)
def z3_15_21_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,98246,9234754983655,0,0,0,⟨139759190950558,137685100929638,142608034511205,140945176432942,139939469430326,138096571122884,142730464167381,141279693020361⟩⟩⟩]
theorem z3_15_21_rh : LJ.Edge.check grid offers (3,15,21) (chop cube 0 Cell.right) z3_15_21_rb z3_15_21_rc = true := by decide +kernel
theorem z3_15_21_ok : Q.Covered grid (book g offers) (3,15,21) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_15_21_l) (Q.Covered.charge z3_15_21_r (funded g offers_ready z3_15_21_rc z3_15_21_rh)))
def z3_15_22_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,94233,8867846882736,0,0,0,⟨137685100929638,130328701410310,140945176432942,134467585389611,138096571122884,131320091597037,141279693020361,135334413522691⟩⟩⟩]
theorem z3_15_22_rh : LJ.Edge.check grid offers (3,15,22) (chop cube 0 Cell.right) z3_15_22_rb z3_15_22_rc = true := by decide +kernel
theorem z3_15_22_ok : Q.Covered grid (book g offers) (3,15,22) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_15_22_l) (Q.Covered.charge z3_15_22_r (funded g offers_ready z3_15_22_rc z3_15_22_rh)))
theorem z3_15_23_ok : Q.Covered grid (book g offers) (3,15,23) cube :=
  (Q.Covered.free z3_15_23_)
theorem z3_15_24_ok : Q.Covered grid (book g offers) (3,15,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z3_15_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_15_24_rll) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_15_24_rlrll) (Q.Covered.free z3_15_24_rlrlr)) (Q.Covered.free z3_15_24_rlrr))) (Q.Covered.free z3_15_24_rr)))
theorem z3_16_16_ok : Q.Covered grid (book g offers) (3,16,16) cube :=
  (Q.Covered.free z3_16_16_)
theorem z3_16_17_ok : Q.Covered grid (book g offers) (3,16,17) cube :=
  (Q.Covered.free z3_16_17_)
theorem z3_16_18_ok : Q.Covered grid (book g offers) (3,16,18) cube :=
  (Q.Covered.free z3_16_18_)
theorem z3_16_19_ok : Q.Covered grid (book g offers) (3,16,19) cube :=
  (Q.Covered.free z3_16_19_)
theorem z3_16_20_ok : Q.Covered grid (book g offers) (3,16,20) cube :=
  (Q.Covered.free z3_16_20_)
def z3_16_21_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,98916,9295884390319,0,0,0,⟨142608034511205,140945176432942,147974981148577,147100159485827,142730464167381,141279693020361,147996254927874,147298623597994⟩⟩⟩]
theorem z3_16_21_rh : LJ.Edge.check grid offers (3,16,21) (chop cube 0 Cell.right) z3_16_21_rb z3_16_21_rc = true := by decide +kernel
theorem z3_16_21_ok : Q.Covered grid (book g offers) (3,16,21) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_16_21_l) (Q.Covered.charge z3_16_21_r (funded g offers_ready z3_16_21_rc z3_16_21_rh)))
def z3_16_22_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,89837,8464451835629,0,0,0,⟨140945176432942,134467585389611,147100159485827,142265887079399,141279693020361,135334413522691,147298623597994,142913321806214⟩⟩⟩]
theorem z3_16_22_rh : LJ.Edge.check grid offers (3,16,22) (chop cube 0 Cell.right) z3_16_22_rb z3_16_22_rc = true := by decide +kernel
theorem z3_16_22_ok : Q.Covered grid (book g offers) (3,16,22) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_16_22_l) (Q.Covered.charge z3_16_22_r (funded g offers_ready z3_16_22_rc z3_16_22_rh)))
theorem z3_16_23_ok : Q.Covered grid (book g offers) (3,16,23) cube :=
  (Q.Covered.free z3_16_23_)
theorem z3_16_24_ok : Q.Covered grid (book g offers) (3,16,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z3_16_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_16_24_rll) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z3_16_24_rlrll) (Q.Covered.split 0 (Q.Covered.free z3_16_24_rlrlrl) (Q.Covered.split 2 (Q.Covered.free z3_16_24_rlrlrrl) (Q.Covered.split 1 (Q.Covered.free z3_16_24_rlrlrrrl) (Q.Covered.split 0 (Q.Covered.free z3_16_24_rlrlrrrrl) (Q.Covered.split 2 (Q.Covered.free z3_16_24_rlrlrrrrrl) (Q.Covered.free z3_16_24_rlrlrrrrrr))))))) (Q.Covered.free z3_16_24_rlrr))) (Q.Covered.free z3_16_24_rr)))
def z3_17_17_rc : List Claim := [⟨4,⟨1713645,1774728,-13705345687144524618969,16000632405564676000000,246510000000000000000000,69104,6543289433331,69104,6543289433331,0,⟨140577180758471,143844305863289,143844305863289,147928846916346,140305345585975,143594388109294,143594388109294,147670545472006⟩⟩⟩,⟨2,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,86459,8153471354179,86459,8153471354179,0,⟨140577180758471,143844305863289,143844305863289,147928846916346,140305345585975,143594388109294,143594388109294,147670545472006⟩⟩⟩]
theorem z3_17_17_rh : LJ.Edge.check grid offers (3,17,17) (chop cube 0 Cell.right) z3_17_17_rb z3_17_17_rc = true := by decide +kernel
theorem z3_17_17_ok : Q.Covered grid (book g offers) (3,17,17) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_17_17_l) (Q.Covered.charge z3_17_17_r (funded g offers_ready z3_17_17_rc z3_17_17_rh)))
def z3_17_18_rc : List Claim := [⟨4,⟨1713645,1774728,-13705345687144524618969,16000632405564676000000,246510000000000000000000,20614,1964654688421,20614,1964654688421,0,⟨143844305863289,146614737503090,147928846916346,151732397384712,143594388109294,146434075112851,147670545472006,151504874336358⟩⟩⟩,⟨2,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,111041,10395429709415,0,0,0,⟨143844305863289,146614737503090,147928846916346,151732397384712,143594388109294,146434075112851,147670545472006,151504874336358⟩⟩⟩]
theorem z3_17_18_rh : LJ.Edge.check grid offers (3,17,18) (chop cube 0 Cell.right) z3_17_18_rb z3_17_18_rc = true := by decide +kernel
theorem z3_17_18_ok : Q.Covered grid (book g offers) (3,17,18) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_17_18_l) (Q.Covered.charge z3_17_18_r (funded g offers_ready z3_17_18_rc z3_17_18_rh)))
def z3_17_19_rc : List Claim := [⟨4,⟨1713645,1774728,-13705345687144524618969,16000632405564676000000,246510000000000000000000,20614,1964654688421,20614,1964654688421,0,⟨146614737503090,147850496384863,151732397384712,153938687767416,146434075112851,147775083723462,151504874336358,153779347981412⟩⟩⟩,⟨2,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,111041,10395429709415,0,0,0,⟨146614737503090,147850496384863,151732397384712,153938687767416,146434075112851,147775083723462,151504874336358,153779347981412⟩⟩⟩]
theorem z3_17_19_rh : LJ.Edge.check grid offers (3,17,19) (chop cube 0 Cell.right) z3_17_19_rb z3_17_19_rc = true := by decide +kernel
theorem z3_17_19_ok : Q.Covered grid (book g offers) (3,17,19) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_17_19_l) (Q.Covered.charge z3_17_19_r (funded g offers_ready z3_17_19_rc z3_17_19_rh)))
def z3_17_20_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,118357,11052331760985,0,0,0,⟨147850496384863,147974981148577,153938687767416,154753638055692,147775083723462,147996254927874,153779347981412,154663686833693⟩⟩⟩]
theorem z3_17_20_rh : LJ.Edge.check grid offers (3,17,20) (chop cube 0 Cell.right) z3_17_20_rb z3_17_20_rc = true := by decide +kernel
theorem z3_17_20_ok : Q.Covered grid (book g offers) (3,17,20) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_17_20_l) (Q.Covered.charge z3_17_20_r (funded g offers_ready z3_17_20_rc z3_17_20_rh)))
def z3_17_21_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,118357,11052331760985,0,0,0,⟨147974981148577,147100159485827,154753638055692,154924457531567,147996254927874,147298623597994,154663686833693,154968322219977⟩⟩⟩]
theorem z3_17_21_rh : LJ.Edge.check grid offers (3,17,21) (chop cube 0 Cell.right) z3_17_21_rb z3_17_21_rc = true := by decide +kernel
theorem z3_17_21_ok : Q.Covered grid (book g offers) (3,17,21) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_17_21_l) (Q.Covered.charge z3_17_21_r (funded g offers_ready z3_17_21_rc z3_17_21_rh)))
def z3_17_22_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,102008,9577502889080,0,0,0,⟨147100159485827,142265887079399,154924457531567,152197699326607,147298623597994,142913321806214,154968322219977,152592978394857⟩⟩⟩]
theorem z3_17_22_rh : LJ.Edge.check grid offers (3,17,22) (chop cube 0 Cell.right) z3_17_22_rb z3_17_22_rc = true := by decide +kernel
theorem z3_17_22_ok : Q.Covered grid (book g offers) (3,17,22) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_17_22_l) (Q.Covered.charge z3_17_22_r (funded g offers_ready z3_17_22_rc z3_17_22_rh)))
def z3_17_23_rlc : List Claim := [⟨18,⟨16216250,17222500,-217187159138782464751,53624390204398278400,163500000000000000000000000,235587,20647717894259,235587,20647717894259,0,⟨61650183093807,56911188904615,64386645449007,59955050635563,64858506463401,60323248800230,67524145545721,63262481501062⟩⟩⟩,⟨0,⟨16216250,17222500,-6485547904469234223,1601308074094483200,10900000000000000000000000,182148,16521507843163,182148,16521507843163,0,⟨61650183093807,56911188904615,64386645449007,59955050635563,64858506463401,60323248800230,67524145545721,63262481501062⟩⟩⟩,⟨1,⟨16216250,17222500,-42953326156533374519,10605350387786489600,5450000000000000000000,318638,25977772196454,0,0,0,⟨61650183093807,56911188904615,64386645449007,59955050635563,64858506463401,60323248800230,67524145545721,63262481501062⟩⟩⟩,⟨0,⟨16216250,17222500,-101509098922562151457,25063008105566828800,20437500000000000000000,187071,16920996489444,0,0,0,⟨61650183093807,56911188904615,64386645449007,59955050635563,64858506463401,60323248800230,67524145545721,63262481501062⟩⟩⟩]
theorem z3_17_23_rlh : LJ.Edge.check grid offers (3,17,23) (chop (chop cube 2 Cell.right) 1 Cell.left) z3_17_23_rlb z3_17_23_rlc = true := by decide +kernel
def z3_17_23_rrc : List Claim := [⟨18,⟨16216250,17222500,-217187159138782464751,53624390204398278400,163500000000000000000000000,211295,18831463332797,211295,18831463332797,0,⟨64386645449007,59955050635563,66907879715320,62747688490453,67524145545721,63262481501062,69989455076061,65972179178315⟩⟩⟩,⟨0,⟨16216250,17222500,-6485547904469234223,1601308074094483200,10900000000000000000000000,175698,15992681474844,175698,15992681474844,0,⟨64386645449007,59955050635563,66907879715320,62747688490453,67524145545721,63262481501062,69989455076061,65972179178315⟩⟩⟩,⟨1,⟨16216250,17222500,-42953326156533374519,10605350387786489600,5450000000000000000000,312057,25610055949903,0,0,0,⟨64386645449007,59955050635563,66907879715320,62747688490453,67524145545721,63262481501062,69989455076061,65972179178315⟩⟩⟩,⟨0,⟨16216250,17222500,-101509098922562151457,25063008105566828800,20437500000000000000000,190890,17228367441621,0,0,0,⟨64386645449007,59955050635563,66907879715320,62747688490453,67524145545721,63262481501062,69989455076061,65972179178315⟩⟩⟩]
theorem z3_17_23_rrh : LJ.Edge.check grid offers (3,17,23) (chop (chop cube 2 Cell.right) 1 Cell.right) z3_17_23_rrb z3_17_23_rrc = true := by decide +kernel
theorem z3_17_23_ok : Q.Covered grid (book g offers) (3,17,23) cube :=
  (Q.Covered.split 2 (Q.Covered.free z3_17_23_l) (Q.Covered.split 1 (Q.Covered.charge z3_17_23_rl (funded g offers_ready z3_17_23_rlc z3_17_23_rlh)) (Q.Covered.charge z3_17_23_rr (funded g offers_ready z3_17_23_rrc z3_17_23_rrh))))
def z3_17_24_lllc : List Claim := [⟨18,⟨193185815850000,203867137858770,15492421482489440119,-3351524387774892400,12675000000000000000000000,197321,17740846793047,197321,17740846793047,0,⟨56911188904615,53320643584285,62747688490453,58838382893480,60323248800230,56509337271993,65972179178315,61862880057425⟩⟩⟩,⟨0,⟨193185815850000,203867137858770,462627910781359287,-100081754630905200,845000000000000000000000,172174,15701218197196,172174,15701218197196,0,⟨56911188904615,53320643584285,62747688490453,58838382893480,60323248800230,56509337271993,65972179178315,61862880057425⟩⟩⟩,⟨1,⟨193185815850000,203867137858770,25579341895480323619,-5355532377386080000,5070000000000000000000,308512,25407842343484,0,0,0,⟨56911188904615,53320643584285,62747688490453,58838382893480,60323248800230,56509337271993,65972179178315,61862880057425⟩⟩⟩,⟨0,⟨193185815850000,203867137858770,603181307186951769041,-130484553015003690400,132031250000000000000000,192897,17388998590081,0,0,0,⟨56911188904615,53320643584285,62747688490453,58838382893480,60323248800230,56509337271993,65972179178315,61862880057425⟩⟩⟩]
theorem z3_17_24_lllh : LJ.Edge.check grid offers (3,17,24) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) z3_17_24_lllb z3_17_24_lllc = true := by decide +kernel
theorem z3_17_24_ok : Q.Covered grid (book g offers) (3,17,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z3_17_24_lll (funded g offers_ready z3_17_24_lllc z3_17_24_lllh)) (Q.Covered.free z3_17_24_llr)) (Q.Covered.free z3_17_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_17_24_rll) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z3_17_24_rlrllll) (Q.Covered.split 2 (Q.Covered.free z3_17_24_rlrlllrl) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z3_17_24_rlrlllrrll) (Q.Covered.split 2 (Q.Covered.free z3_17_24_rlrlllrrlrl) (Q.Covered.free z3_17_24_rlrlllrrlrr))) (Q.Covered.free z3_17_24_rlrlllrrr)))) (Q.Covered.free z3_17_24_rlrllr)) (Q.Covered.free z3_17_24_rlrlr)) (Q.Covered.free z3_17_24_rlrr))) (Q.Covered.free z3_17_24_rr)))
def z3_18_18_rc : List Claim := [⟨4,⟨1713645,1774728,-13705345687144524618969,16000632405564676000000,246510000000000000000000,8060,768586795477,8060,768586795477,0,⟨147928846916346,151732397384712,151732397384712,156812607114351,147670545472006,151504874336358,151504874336358,156568962441474⟩⟩⟩,⟨2,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,81726,7716351214038,81726,7716351214038,0,⟨147928846916346,151732397384712,151732397384712,156812607114351,147670545472006,151504874336358,151504874336358,156568962441474⟩⟩⟩]
theorem z3_18_18_rh : LJ.Edge.check grid offers (3,18,18) (chop cube 0 Cell.right) z3_18_18_rb z3_18_18_rc = true := by decide +kernel
theorem z3_18_18_ok : Q.Covered grid (book g offers) (3,18,18) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_18_18_l) (Q.Covered.charge z3_18_18_r (funded g offers_ready z3_18_18_rc z3_18_18_rh)))
def z3_18_19_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,108737,10187504984435,0,0,0,⟨151732397384712,153938687767416,156812607114351,160190293631280,151504874336358,153779347981412,156568962441474,159971550404425⟩⟩⟩]
theorem z3_18_19_rh : LJ.Edge.check grid offers (3,18,19) (chop cube 0 Cell.right) z3_18_19_rb z3_18_19_rc = true := by decide +kernel
theorem z3_18_19_ok : Q.Covered grid (book g offers) (3,18,19) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_18_19_l) (Q.Covered.charge z3_18_19_r (funded g offers_ready z3_18_19_rc z3_18_19_rh)))
def z3_18_20_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,111948,10477146688538,0,0,0,⟨153938687767416,154753638055692,160190293631280,161822735665917,153779347981412,154663686833693,159971550404425,161642598996053⟩⟩⟩]
theorem z3_18_20_rh : LJ.Edge.check grid offers (3,18,20) (chop cube 0 Cell.right) z3_18_20_rb z3_18_20_rc = true := by decide +kernel
theorem z3_18_20_ok : Q.Covered grid (book g offers) (3,18,20) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_18_20_l) (Q.Covered.charge z3_18_20_r (funded g offers_ready z3_18_20_rc z3_18_20_rh)))
def z3_18_21_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,111948,10477146688538,0,0,0,⟨154753638055692,154924457531567,161822735665917,163206940722366,154663686833693,154968322219977,161642598996053,163113454417169⟩⟩⟩]
theorem z3_18_21_rh : LJ.Edge.check grid offers (3,18,21) (chop cube 0 Cell.right) z3_18_21_rb z3_18_21_rc = true := by decide +kernel
theorem z3_18_21_ok : Q.Covered grid (book g offers) (3,18,21) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_18_21_l) (Q.Covered.charge z3_18_21_r (funded g offers_ready z3_18_21_rc z3_18_21_rh)))
def z3_18_22_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,105290,9875526766690,0,0,0,⟨154924457531567,152197699326607,163206940722366,162836309895478,154968322219977,152592978394857,163113454417169,162995021517248⟩⟩⟩]
theorem z3_18_22_rh : LJ.Edge.check grid offers (3,18,22) (chop cube 0 Cell.right) z3_18_22_rb z3_18_22_rc = true := by decide +kernel
theorem z3_18_22_ok : Q.Covered grid (book g offers) (3,18,22) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_18_22_l) (Q.Covered.charge z3_18_22_r (funded g offers_ready z3_18_22_rc z3_18_22_rh)))
def z3_18_23_rc : List Claim := [⟨18,⟨8108125,8611250,-217187159138782464751,53624390204398278400,163500000000000000000000000,197321,17740846793047,197321,17740846793047,0,⟨66907879715320,62747688490453,72517608068460,68940564473714,69989455076061,65972179178315,75505351788515,72021254077764⟩⟩⟩,⟨0,⟨8108125,8611250,-6485547904469234223,1601308074094483200,10900000000000000000000000,172174,15701218197196,172174,15701218197196,0,⟨66907879715320,62747688490453,72517608068460,68940564473714,69989455076061,65972179178315,75505351788515,72021254077764⟩⟩⟩,⟨1,⟨8108125,8611250,-42953326156533374519,10605350387786489600,5450000000000000000000,308512,25407842343484,0,0,0,⟨66907879715320,62747688490453,72517608068460,68940564473714,69989455076061,65972179178315,75505351788515,72021254077764⟩⟩⟩,⟨0,⟨8108125,8611250,-101509098922562151457,25063008105566828800,20437500000000000000000,192897,17388998590081,0,0,0,⟨66907879715320,62747688490453,72517608068460,68940564473714,69989455076061,65972179178315,75505351788515,72021254077764⟩⟩⟩]
theorem z3_18_23_rh : LJ.Edge.check grid offers (3,18,23) (chop cube 2 Cell.right) z3_18_23_rb z3_18_23_rc = true := by decide +kernel
theorem z3_18_23_ok : Q.Covered grid (book g offers) (3,18,23) cube :=
  (Q.Covered.split 2 (Q.Covered.free z3_18_23_l) (Q.Covered.charge z3_18_23_r (funded g offers_ready z3_18_23_rc z3_18_23_rh)))
def z3_18_24_lllc : List Claim := [⟨18,⟨203068258575000,216836573505465,15492421482489440119,-3351524387774892400,12675000000000000000000000,159036,14599435978775,159036,14599435978775,0,⟨62747688490453,58843593291936,68940564473714,64747681465978,65972179178315,61856410584788,72021254077764,67637461181952⟩⟩⟩,⟨0,⟨203068258575000,216836573505465,462627910781359287,-100081754630905200,845000000000000000000000,161246,14786400776508,161246,14786400776508,0,⟨62747688490453,58843593291936,68940564473714,64747681465978,65972179178315,61856410584788,72021254077764,67637461181952⟩⟩⟩,⟨1,⟨203068258575000,216836573505465,25579341895480323619,-5355532377386080000,5070000000000000000000,299234,24865099759913,0,0,0,⟨62747688490453,58843593291936,68940564473714,64747681465978,65972179178315,61856410584788,72021254077764,67637461181952⟩⟩⟩,⟨0,⟨203068258575000,216836573505465,603181307186951769041,-130484553015003690400,132031250000000000000000,195257,17577077480566,0,0,0,⟨62747688490453,58843593291936,68940564473714,64747681465978,65972179178315,61856410584788,72021254077764,67637461181952⟩⟩⟩]
theorem z3_18_24_lllh : LJ.Edge.check grid offers (3,18,24) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) z3_18_24_lllb z3_18_24_lllc = true := by decide +kernel
def z3_18_24_llrc : List Claim := [⟨21,⟨213333223047585,230604888435930,5207073772108330566420542763888310219502996272090041105469,-1054864041563542752502202933475502953909064798897672000000,2037897154150646062305248251090142387679570000000000000000000,305461,25231511727051,0,0,0,⟨58843593291936,54603034428700,64747681465978,60154769955696,61856410584788,57385795315378,67637461181952,62837493128765⟩⟩⟩,⟨0,⟨213333223047585,230604888435930,20023951300181346404507847548235122078608775739401849743583,-4095240536801192901937834213767451735973256936381404000000,8772488134205616235146025902272228082028188281250000000000000000,194548,17520666035379,0,0,0,⟨58843593291936,54603034428700,64747681465978,60154769955696,61856410584788,57385795315378,67637461181952,62837493128765⟩⟩⟩]
theorem z3_18_24_llrh : LJ.Edge.check grid offers (3,18,24) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) z3_18_24_llrb z3_18_24_llrc = true := by decide +kernel
def z3_18_24_rlrlrrrrc : List Claim := [⟨17,⟨8593160383800000,8899435150063680,-325920325003129781,57780888643214144,14475000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨3,⟨8593160383800000,8899435150063680,-54183411663647671,47660784287453650,18093750000000000000000,421138,30322995981616,0,0,0,⟨35465409684330,33449982824776,36366831169706,34302629660260,36269453907815,34203537433752,37176799955869,35064413488464⟩⟩⟩]
theorem z3_18_24_rlrlrrrrh : LJ.Edge.check grid offers (3,18,24) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) z3_18_24_rlrlrrrrb z3_18_24_rlrlrrrrc = true := by decide +kernel
def z3_18_24_rlrrrlc : List Claim := [⟨17,⟨2131723703327940,2255141986389120,-325920325003129781,57780888643214144,14475000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨3,⟨2131723703327940,2255141986389120,-54183411663647671,47660784287453650,18093750000000000000000,420974,30318235378854,0,0,0,⟨37414814139066,33493459049752,38311939503276,34293411709270,39171593613624,35064413488464,40076656462480,35880500413033⟩⟩⟩]
theorem z3_18_24_rlrrrlh : LJ.Edge.check grid offers (3,18,24) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.right) 1 Cell.left) z3_18_24_rlrrrlb z3_18_24_rlrrrlc = true := by decide +kernel
def z3_18_24_rrlc : List Claim := [⟨21,⟨264658045410510,299446463088255,3151254137213069086925988282817147825874431,-491117492079625540643534164014159016000000,36343430569121472644347500000000000000000000000,423532,30391655156090,0,0,0,⟨31753466039843,22483195036587,35052300113425,24771141077271,33293305117019,23501502150481,36655730090217,25968204316926⟩⟩⟩]
theorem z3_18_24_rrlh : LJ.Edge.check grid offers (3,18,24) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) z3_18_24_rrlb z3_18_24_rrlc = true := by decide +kernel
theorem z3_18_24_ok : Q.Covered grid (book g offers) (3,18,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z3_18_24_lll (funded g offers_ready z3_18_24_lllc z3_18_24_lllh)) (Q.Covered.charge z3_18_24_llr (funded g offers_ready z3_18_24_llrc z3_18_24_llrh))) (Q.Covered.free z3_18_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_18_24_rll) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z3_18_24_rlrll) (Q.Covered.split 1 (Q.Covered.free z3_18_24_rlrlrl) (Q.Covered.split 2 (Q.Covered.free z3_18_24_rlrlrrl) (Q.Covered.split 0 (Q.Covered.free z3_18_24_rlrlrrrl) (Q.Covered.charge z3_18_24_rlrlrrrr (funded g offers_ready z3_18_24_rlrlrrrrc z3_18_24_rlrlrrrrh)))))) (Q.Covered.split 2 (Q.Covered.free z3_18_24_rlrrl) (Q.Covered.split 1 (Q.Covered.charge z3_18_24_rlrrrl (funded g offers_ready z3_18_24_rlrrrlc z3_18_24_rlrrrlh)) (Q.Covered.free z3_18_24_rlrrrr))))) (Q.Covered.split 2 (Q.Covered.charge z3_18_24_rrl (funded g offers_ready z3_18_24_rrlc z3_18_24_rrlh)) (Q.Covered.free z3_18_24_rrr))))
theorem z3_19_19_ok : Q.Covered grid (book g offers) (3,19,19) cube :=
  (Q.Covered.free z3_19_19_)
theorem z3_19_20_ok : Q.Covered grid (book g offers) (3,19,20) cube :=
  (Q.Covered.free z3_19_20_)
theorem z3_19_21_ok : Q.Covered grid (book g offers) (3,19,21) cube :=
  (Q.Covered.free z3_19_21_)
def z3_19_22_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,101788,9557492225389,0,0,0,⟨163206940722366,162836309895478,169400176392055,170996027807062,163113454417169,162995021517248,169228212885533,170999338063036⟩⟩⟩]
theorem z3_19_22_rh : LJ.Edge.check grid offers (3,19,22) (chop cube 0 Cell.right) z3_19_22_rb z3_19_22_rc = true := by decide +kernel
theorem z3_19_22_ok : Q.Covered grid (book g offers) (3,19,22) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_19_22_l) (Q.Covered.charge z3_19_22_r (funded g offers_ready z3_19_22_rc z3_19_22_rh)))
def z3_19_23_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,102116,9587324783622,0,0,0,⟨162836309895478,158041638071211,170996027807062,168634825447945,162995021517248,158645543748791,170999338063036,168976392050764⟩⟩⟩]
theorem z3_19_23_rh : LJ.Edge.check grid offers (3,19,23) (chop cube 0 Cell.right) z3_19_23_rb z3_19_23_rc = true := by decide +kernel
theorem z3_19_23_ok : Q.Covered grid (book g offers) (3,19,23) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_19_23_l) (Q.Covered.charge z3_19_23_r (funded g offers_ready z3_19_23_rc z3_19_23_rh)))
def z3_19_24_lllc : List Claim := [⟨21,⟨213269489775000,230157137322405,458752805697277537920738575256597717283197421,-95681397959113739315319063660297598489722400,101385677850934381508744405310000000000000000000,298316,24810347313187,0,0,0,⟨68940564473714,64753515561648,73705865552522,69356406041803,72021254077764,67632768976151,76711210270756,72173371326585⟩⟩⟩,⟨0,⟨213269489775000,230157137322405,6735946915463765109249899670575477878945007867,-1449622700200707658259154502118708185410684800,281261211472844885482574839572656250000000000000000,196711,17692516319291,0,0,0,⟨68940564473714,64753515561648,73705865552522,69356406041803,72021254077764,67632768976151,76711210270756,72173371326585⟩⟩⟩]
theorem z3_19_24_lllh : LJ.Edge.check grid offers (3,19,24) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) z3_19_24_lllb z3_19_24_lllc = true := by decide +kernel
def z3_19_24_llrlc : List Claim := [⟨21,⟨453365224678890,477201922192215,1558588100078041073497802756155352664298165787259618200447,-316349935538640015659918768253704553220260275702696000000,592718867856970597193902077205576839539910000000000000000000,302381,25051366705683,0,0,0,⟨64753515561648,62514592694406,69356406041803,67010066969002,67632768976151,65286438807535,72173371326585,69726657866095⟩⟩⟩,⟨0,⟨453365224678890,477201922192215,499323441880365675641453621675955426783480956131168278281,-103652112072744465494437376129058300059807759043008000000,161954700166008094123497018964087892214817968750000000000000000,196002,17636267799091,0,0,0,⟨64753515561648,62514592694406,69356406041803,67010066969002,67632768976151,65286438807535,72173371326585,69726657866095⟩⟩⟩]
theorem z3_19_24_llrlh : LJ.Edge.check grid offers (3,19,24) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) z3_19_24_llrlb z3_19_24_llrlc = true := by decide +kernel
theorem z3_19_24_ok : Q.Covered grid (book g offers) (3,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z3_19_24_lll (funded g offers_ready z3_19_24_lllc z3_19_24_lllh)) (Q.Covered.split 2 (Q.Covered.charge z3_19_24_llrl (funded g offers_ready z3_19_24_llrlc z3_19_24_llrlh)) (Q.Covered.free z3_19_24_llrr))) (Q.Covered.free z3_19_24_lr)) (Q.Covered.split 2 (Q.Covered.free z3_19_24_rl) (Q.Covered.split 2 (Q.Covered.free z3_19_24_rrl) (Q.Covered.free z3_19_24_rrr))))
def z3_20_20_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,69535,6583509517387,69535,6583509517387,0,⟨164617568169378,166968897385040,166968897385040,169805605767300,164385492060583,166749158719428,166749158719428,169580629790079⟩⟩⟩]
theorem z3_20_20_rh : LJ.Edge.check grid offers (3,20,20) (chop cube 0 Cell.right) z3_20_20_rb z3_20_20_rc = true := by decide +kernel
theorem z3_20_20_ok : Q.Covered grid (book g offers) (3,20,20) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_20_20_l) (Q.Covered.charge z3_20_20_r (funded g offers_ready z3_20_20_rc z3_20_20_rh)))
def z3_20_21_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,83884,7915852835416,22068,2103035479324,0,⟨166968897385040,169400176392055,169805605767300,172934040758821,166749158719428,169228212885533,169580629790079,172731498723400⟩⟩⟩]
theorem z3_20_21_rh : LJ.Edge.check grid offers (3,20,21) (chop cube 0 Cell.right) z3_20_21_rb z3_20_21_rc = true := by decide +kernel
theorem z3_20_21_ok : Q.Covered grid (book g offers) (3,20,21) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_20_21_l) (Q.Covered.charge z3_20_21_r (funded g offers_ready z3_20_21_rc z3_20_21_rh)))
def z3_20_22_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,91656,8631552842919,0,0,0,⟨169400176392055,170996027807062,172934040758821,175808580174530,169228212885533,170999338063036,172731498723400,175733326988305⟩⟩⟩]
theorem z3_20_22_rh : LJ.Edge.check grid offers (3,20,22) (chop cube 0 Cell.right) z3_20_22_rb z3_20_22_rc = true := by decide +kernel
theorem z3_20_22_ok : Q.Covered grid (book g offers) (3,20,22) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_20_22_l) (Q.Covered.charge z3_20_22_r (funded g offers_ready z3_20_22_rc z3_20_22_rh)))
def z3_20_23_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,102116,9587324783622,0,0,0,⟨170996027807062,168634825447945,175808580174530,174974611028127,170999338063036,168976392050764,175733326988305,175175089585863⟩⟩⟩]
theorem z3_20_23_rh : LJ.Edge.check grid offers (3,20,23) (chop cube 0 Cell.right) z3_20_23_rb z3_20_23_rc = true := by decide +kernel
theorem z3_20_23_ok : Q.Covered grid (book g offers) (3,20,23) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_20_23_l) (Q.Covered.charge z3_20_23_r (funded g offers_ready z3_20_23_rc z3_20_23_rh)))
theorem z3_20_24_ok : Q.Covered grid (book g offers) (3,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_20_24_ll) (Q.Covered.free z3_20_24_lr)) (Q.Covered.split 2 (Q.Covered.free z3_20_24_rl) (Q.Covered.split 2 (Q.Covered.free z3_20_24_rrl) (Q.Covered.split 2 (Q.Covered.free z3_20_24_rrrl) (Q.Covered.free z3_20_24_rrrr)))))
def z3_21_21_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,56689,5380329470417,56689,5380329470417,0,⟨169805605767300,172934040758821,172934040758821,177050681303405,169580629790079,172731498723400,172731498723400,176834923021443⟩⟩⟩]
theorem z3_21_21_rh : LJ.Edge.check grid offers (3,21,21) (chop cube 0 Cell.right) z3_21_21_rb z3_21_21_rc = true := by decide +kernel
theorem z3_21_21_ok : Q.Covered grid (book g offers) (3,21,21) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_21_21_l) (Q.Covered.charge z3_21_21_r (funded g offers_ready z3_21_21_rc z3_21_21_rh)))
def z3_21_22_rllc : List Claim := [⟨7,⟨6854580,7098912,-6834076854828639300279,7978605872601916000000,123255000000000000000000,93414,8792806575476,0,0,0,⟨172934040758821,174807047775780,175136028348804,177454915480654,172731498723400,174654244410959,174922440420913,177274837621120⟩⟩⟩]
theorem z3_21_22_rllh : LJ.Edge.check grid offers (3,21,22) (chop (chop (chop cube 0 Cell.right) 2 Cell.left) 1 Cell.left) z3_21_22_rllb z3_21_22_rllc = true := by decide +kernel
def z3_21_22_rlrc : List Claim := [⟨7,⟨6854580,7098912,-6834076854828639300279,7978605872601916000000,123255000000000000000000,56689,5380329470417,56689,5380329470417,0,⟨175136028348804,177454915480654,177050681303405,179807840362969,174922440420913,177274837621120,176834923021443,179609775185100⟩⟩⟩]
theorem z3_21_22_rlrh : LJ.Edge.check grid offers (3,21,22) (chop (chop (chop cube 0 Cell.right) 2 Cell.left) 1 Cell.right) z3_21_22_rlrb z3_21_22_rlrc = true := by decide +kernel
def z3_21_22_rrc : List Claim := [⟨7,⟨3427290,3549456,-6834076854828639300279,7978605872601916000000,123255000000000000000000,93783,8826622524668,0,0,0,⟨174807047775780,175808580174530,179807840362969,181699220069818,174654244410959,175733326988305,179609775185100,181545904300177⟩⟩⟩]
theorem z3_21_22_rrh : LJ.Edge.check grid offers (3,21,22) (chop (chop cube 0 Cell.right) 2 Cell.right) z3_21_22_rrb z3_21_22_rrc = true := by decide +kernel
theorem z3_21_22_ok : Q.Covered grid (book g offers) (3,21,22) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_21_22_l) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.charge z3_21_22_rll (funded g offers_ready z3_21_22_rllc z3_21_22_rllh)) (Q.Covered.charge z3_21_22_rlr (funded g offers_ready z3_21_22_rlrc z3_21_22_rlrh))) (Q.Covered.charge z3_21_22_rr (funded g offers_ready z3_21_22_rrc z3_21_22_rrh))))
theorem z3_21_23_ok : Q.Covered grid (book g offers) (3,21,23) cube :=
  (Q.Covered.free z3_21_23_)
def z3_21_24_lllrc : List Claim := [⟨7,⟨91098602024400,94345818284160,-6834076854828639300279,7978605872601916000000,123255000000000000000000,81916,7733929302880,0,0,0,⟨174974611028127,171714175529659,182920417932892,180906562111910,175175089585863,172086593548089,182962963344728,181129724605658⟩⟩⟩,⟨13,⟨457780250100000,502679310919620,14170292911500557326185305553881016388595459971,-2922775119124943974611549156806140890803442400,4062466170178734269425713735810000000000000000000,204789,18327686296835,0,0,0,⟨78055294550718,73558942008152,81599879075012,77104672812707,79525269585485,74930831472345,83060776612402,78470342658372⟩⟩⟩,⟨0,⟨457780250100000,502679310919620,16127918574495699313318801435066178540460339763,-3411125366155060410474647978754177777481187200,2887461123570505429580974891028906250000000000000000,188565,17041506607913,0,0,0,⟨78055294550718,73558942008152,81599879075012,77104672812707,79525269585485,74930831472345,83060776612402,78470342658372⟩⟩⟩]
theorem z3_21_24_lllrh : LJ.Edge.check grid offers (3,21,24) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.right) z3_21_24_lllrb z3_21_24_lllrc = true := by decide +kernel
theorem z3_21_24_ok : Q.Covered grid (book g offers) (3,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z3_21_24_llll) (Q.Covered.charge z3_21_24_lllr (funded g offers_ready z3_21_24_lllrc z3_21_24_lllrh))) (Q.Covered.free z3_21_24_llr)) (Q.Covered.split 2 (Q.Covered.free z3_21_24_lrl) (Q.Covered.free z3_21_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_21_24_rll) (Q.Covered.free z3_21_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z3_21_24_rrl) (Q.Covered.split 2 (Q.Covered.free z3_21_24_rrrl) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z3_21_24_rrrrll) (Q.Covered.free z3_21_24_rrrrlr)) (Q.Covered.split 2 (Q.Covered.free z3_21_24_rrrrrl) (Q.Covered.free z3_21_24_rrrrrr)))))))
def z3_22_22_rllc : List Claim := [⟨7,⟨6854580,7098912,-6834076854828639300279,7978605872601916000000,123255000000000000000000,56689,5380329470417,56689,5380329470417,0,⟨177050681303405,179807840362969,179807840362969,183343785686889,176834923021443,179609775185100,179609775185100,183135441681832⟩⟩⟩]
theorem z3_22_22_rllh : LJ.Edge.check grid offers (3,22,22) (chop (chop (chop cube 0 Cell.right) 1 Cell.left) 2 Cell.left) z3_22_22_rllb z3_22_22_rllc = true := by decide +kernel
def z3_22_22_rlrc : List Claim := [⟨7,⟨6854580,7098912,-6834076854828639300279,7978605872601916000000,123255000000000000000000,73056,6911665250149,0,0,0,⟨179807840362969,181699220069818,183343785686889,186007686550838,179609775185100,181545904300177,183135441681832,185816230028601⟩⟩⟩]
theorem z3_22_22_rlrh : LJ.Edge.check grid offers (3,22,22) (chop (chop (chop cube 0 Cell.right) 1 Cell.left) 2 Cell.right) z3_22_22_rlrb z3_22_22_rlrc = true := by decide +kernel
def z3_22_22_rrlc : List Claim := [⟨7,⟨6854580,7098912,-6834076854828639300279,7978605872601916000000,123255000000000000000000,0,0,73056,6911665250149,0,⟨179807840362969,183343785686889,181699220069818,186007686550838,179609775185100,183135441681832,181545904300177,185816230028601⟩⟩⟩]
theorem z3_22_22_rrlh : LJ.Edge.check grid offers (3,22,22) (chop (chop (chop cube 0 Cell.right) 1 Cell.right) 2 Cell.left) z3_22_22_rrlb z3_22_22_rrlc = true := by decide +kernel
theorem z3_22_22_ok : Q.Covered grid (book g offers) (3,22,22) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_22_22_l) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z3_22_22_rll (funded g offers_ready z3_22_22_rllc z3_22_22_rllh)) (Q.Covered.charge z3_22_22_rlr (funded g offers_ready z3_22_22_rlrc z3_22_22_rlrh))) (Q.Covered.split 2 (Q.Covered.charge z3_22_22_rrl (funded g offers_ready z3_22_22_rrlc z3_22_22_rrlh)) (Q.Covered.free z3_22_22_rrr))))
def z3_22_23_rc : List Claim := [⟨7,⟨1713645,1774728,-6834076854828639300279,7978605872601916000000,123255000000000000000000,71554,6771771424892,0,0,0,⟨181699220069818,182920417932892,189427938145353,194061801935599,181545904300177,182962963344728,189226293099029,193930528894204⟩⟩⟩]
theorem z3_22_23_rh : LJ.Edge.check grid offers (3,22,23) (chop cube 0 Cell.right) z3_22_23_rb z3_22_23_rc = true := by decide +kernel
theorem z3_22_23_ok : Q.Covered grid (book g offers) (3,22,23) cube :=
  (Q.Covered.split 0 (Q.Covered.free z3_22_23_l) (Q.Covered.charge z3_22_23_r (funded g offers_ready z3_22_23_rc z3_22_23_rh)))
def z3_22_24_lllrc : List Claim := [⟨7,⟨95919976504800,99339051006720,-6834076854828639300279,7978605872601916000000,123255000000000000000000,81922,7734484359632,0,0,0,⟨182920417932892,180905367781584,194061801935599,194849116286653,182962963344728,181125617424586,193930528894204,194890574942033⟩⟩⟩,⟨13,⟨482008174200000,538799327861040,51534640820858199171514688536193580407681843,-10531194476778735439420853918818048976919200,17574544489437646690289414730000000000000000000,203239,18206631308089,0,0,0,⟨81599879075012,77102979462480,86569994481608,82312174566083,83060776612402,78464109314878,88039787093176,83683014742837⟩⟩⟩,⟨0,⟨482008174200000,538799327861040,231224256425902321174593147658260892774233759,-48041537876408301128348676149385454965929600,73409383326959914806701945532031250000000000000000,188214,17013224585816,0,0,0,⟨81599879075012,77102979462480,86569994481608,82312174566083,83060776612402,78464109314878,88039787093176,83683014742837⟩⟩⟩]
theorem z3_22_24_lllrh : LJ.Edge.check grid offers (3,22,24) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.right) z3_22_24_lllrb z3_22_24_lllrc = true := by decide +kernel
def z3_22_24_rrrlrlc : List Claim := [⟨17,⟨3270085696738800,3518412133236480,-1038864549089808853774123483347101791176219905913631,147285154987967113234990578383937031855763254000000,36305783969760417590042315097053898000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z3_22_24_rrrlrlh : LJ.Edge.check grid offers (3,22,24) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.left) z3_22_24_rrrlrlb z3_22_24_rrrlrlc = true := by decide +kernel
def z3_22_24_rrrlrrlc : List Claim := [⟨17,⟨6682007318925600,7083989341325280,-30240190336062670473466929076976411934796073676916111,4241629037165424931635081990067615702294596688000000,889556149584496663983966191046111738000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z3_22_24_rrrlrrlh : LJ.Edge.check grid offers (3,22,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.left) z3_22_24_rrrlrrlb z3_22_24_rrrlrrlc = true := by decide +kernel
def z3_22_24_rrrlrrrc : List Claim := [⟨17,⟨6776205383103120,7188115920284160,-207681015190390191811950178950570893677,29059155606688285889332290573609000000,5841712828073957616250000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z3_22_24_rrrlrrrh : LJ.Edge.check grid offers (3,22,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.right) z3_22_24_rrrlrrrb z3_22_24_rrrlrrrc = true := by decide +kernel
def z3_22_24_rrrrlc : List Claim := [⟨17,⟨1656497846913840,1815883653315600,-658393801440519832799351742971212327012607629591739,93812341294389567537710858825607723268324318400000,24724739565263457440928062607898562000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z3_22_24_rrrrlh : LJ.Edge.check grid offers (3,22,24) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) z3_22_24_rrrrlb z3_22_24_rrrrlc = true := by decide +kernel
def z3_22_24_rrrrrllc : List Claim := [⟨17,⟨6823843244373600,7230553130954880,-208361862639933780972715124120412332621,29513830561473651644579886001690400000,6921548678038707489000000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z3_22_24_rrrrrllh : LJ.Edge.check grid offers (3,22,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) z3_22_24_rrrrrllb z3_22_24_rrrrrllc = true := by decide +kernel
theorem z3_22_24_ok : Q.Covered grid (book g offers) (3,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z3_22_24_llll) (Q.Covered.charge z3_22_24_lllr (funded g offers_ready z3_22_24_lllrc z3_22_24_lllrh))) (Q.Covered.free z3_22_24_llr)) (Q.Covered.split 2 (Q.Covered.free z3_22_24_lrl) (Q.Covered.free z3_22_24_lrr))) (Q.Covered.split 2 (Q.Covered.free z3_22_24_rl) (Q.Covered.split 2 (Q.Covered.free z3_22_24_rrl) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z3_22_24_rrrll) (Q.Covered.split 1 (Q.Covered.charge z3_22_24_rrrlrl (funded g offers_ready z3_22_24_rrrlrlc z3_22_24_rrrlrlh)) (Q.Covered.split 2 (Q.Covered.charge z3_22_24_rrrlrrl (funded g offers_ready z3_22_24_rrrlrrlc z3_22_24_rrrlrrlh)) (Q.Covered.charge z3_22_24_rrrlrrr (funded g offers_ready z3_22_24_rrrlrrrc z3_22_24_rrrlrrrh))))) (Q.Covered.split 2 (Q.Covered.charge z3_22_24_rrrrl (funded g offers_ready z3_22_24_rrrrlc z3_22_24_rrrrlh)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z3_22_24_rrrrrll (funded g offers_ready z3_22_24_rrrrrllc z3_22_24_rrrrrllh)) (Q.Covered.free z3_22_24_rrrrrlr)) (Q.Covered.free z3_22_24_rrrrrr)))))))
theorem z3_23_23_ok : Q.Covered grid (book g offers) (3,23,23) cube :=
  (Q.Covered.free z3_23_23_)
def z3_23_24_rrllc : List Claim := [⟨17,⟨859113432702300,975288370552650,-761457205524147088412006138042673843931,109239161109272149117494990225196000000,31461518862904879887500000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z3_23_24_rrllh : LJ.Edge.check grid offers (3,23,24) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.left) z3_23_24_rrllb z3_23_24_rrllc = true := by decide +kernel
theorem z3_23_24_ok : Q.Covered grid (book g offers) (3,23,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z3_23_24_ll) (Q.Covered.free z3_23_24_lr)) (Q.Covered.split 2 (Q.Covered.free z3_23_24_rl) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.charge z3_23_24_rrll (funded g offers_ready z3_23_24_rrllc z3_23_24_rrllh)) (Q.Covered.free z3_23_24_rrlr)) (Q.Covered.free z3_23_24_rrr))))
def keys012 : List Index := [(3,8,23),(3,8,24),(3,9,9),(3,9,10),(3,9,11),(3,9,12),(3,9,13),(3,9,14),(3,9,15),(3,9,16),(3,9,17),(3,9,18),(3,9,19),(3,9,20),(3,9,21),(3,9,22),(3,9,23),(3,9,24),(3,10,10),(3,10,11),(3,10,12),(3,10,13),(3,10,14),(3,10,15),(3,10,16),(3,10,17),(3,10,18),(3,10,19),(3,10,20),(3,10,21),(3,10,22),(3,10,23),(3,10,24),(3,11,11),(3,11,12),(3,11,13),(3,11,14),(3,11,15),(3,11,16),(3,11,17),(3,11,18),(3,11,19),(3,11,20),(3,11,21),(3,11,22),(3,11,23),(3,11,24),(3,12,12),(3,12,13),(3,12,14),(3,12,15),(3,12,16),(3,12,17),(3,12,18),(3,12,19),(3,12,20),(3,12,21),(3,12,22),(3,12,23),(3,12,24),(3,13,13),(3,13,14),(3,13,15),(3,13,16),(3,13,17),(3,13,18),(3,13,19),(3,13,20),(3,13,21),(3,13,22),(3,13,23),(3,13,24),(3,14,14),(3,14,15),(3,14,16),(3,14,17),(3,14,18),(3,14,19),(3,14,20),(3,14,21),(3,14,22),(3,14,23),(3,14,24),(3,15,15),(3,15,16),(3,15,17),(3,15,18),(3,15,19),(3,15,20),(3,15,21),(3,15,22),(3,15,23),(3,15,24),(3,16,16),(3,16,17),(3,16,18),(3,16,19),(3,16,20),(3,16,21),(3,16,22),(3,16,23),(3,16,24),(3,17,17),(3,17,18),(3,17,19),(3,17,20),(3,17,21),(3,17,22),(3,17,23),(3,17,24),(3,18,18),(3,18,19),(3,18,20),(3,18,21),(3,18,22),(3,18,23),(3,18,24),(3,19,19),(3,19,20),(3,19,21),(3,19,22),(3,19,23),(3,19,24),(3,20,20),(3,20,21),(3,20,22),(3,20,23),(3,20,24),(3,21,21),(3,21,22),(3,21,23),(3,21,24),(3,22,22),(3,22,23),(3,22,24),(3,23,23),(3,23,24)]
theorem ok012 : ∀ r ∈ keys012, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z3_8_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_8_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_9_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_10_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_11_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_12_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_13_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_14_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_15_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_16_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_17_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_9_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_10_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_11_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_12_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_13_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_14_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_15_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_16_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_17_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_10_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_11_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_12_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_13_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_14_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_15_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_16_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_17_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_11_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_12_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_13_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_14_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_15_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_16_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_17_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_12_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_13_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_14_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_15_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_16_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_17_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_13_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_14_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_15_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_16_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_17_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_14_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_15_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_16_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_17_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_15_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_16_16_ok g,
  List.forall_mem_cons.mpr ⟨z3_16_17_ok g,
  List.forall_mem_cons.mpr ⟨z3_16_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_16_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_16_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_16_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_16_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_16_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_16_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_17_17_ok g,
  List.forall_mem_cons.mpr ⟨z3_17_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_17_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_17_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_17_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_17_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_17_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_17_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_18_18_ok g,
  List.forall_mem_cons.mpr ⟨z3_18_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_18_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_18_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_18_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_18_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_18_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z3_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z3_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z3_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z3_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z3_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z3_23_24_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
