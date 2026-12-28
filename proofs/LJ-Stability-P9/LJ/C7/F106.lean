import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
def z6_20_21_llb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1601764131237,2339077361944,584169966175,1571024428788,1587522650038,2328994804137,569579252211,1558452386643⟩⟩]
theorem z6_20_21_ll : Q.admits grid (6,20,21) (⟨874,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z6_20_21_llb = true := by decide +kernel
theorem z6_20_21_lr : Q.admits grid (6,20,21) (⟨874,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_20_21_r : Q.admits grid (6,20,21) (⟨845,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z6_20_22_llb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2339077361944,2649581631998,1571024428788,2337112325435,2328994804137,2654432063881,1558452386643,2335459558040⟩⟩]
theorem z6_20_22_ll : Q.admits grid (6,20,22) (⟨876,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z6_20_22_llb = true := by decide +kernel
theorem z6_20_22_lr : Q.admits grid (6,20,22) (⟨876,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_20_22_r : Q.admits grid (6,20,22) (⟨848,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z6_20_23_llb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2768492501468,1380775682356,2378163569667,1637655665404,2774403067388,1420853301409,2376233921938,1663746300055⟩⟩]
theorem z6_20_23_ll : Q.admits grid (6,20,23) (⟨879,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z6_20_23_llb = true := by decide +kernel
theorem z6_20_23_lr : Q.admits grid (6,20,23) (⟨879,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_20_23_r : Q.admits grid (6,20,23) (⟨851,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_20_24_ll : Q.admits grid (6,20,24) (⟨1083,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_20_24_lrl : Q.admits grid (6,20,24) (⟨1109,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_20_24_lrr : Q.admits grid (6,20,24) (⟨1112,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_20_24_rlll : Q.admits grid (6,20,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_20_24_rllr : Q.admits grid (6,20,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_20_24_rlr : Q.admits grid (6,20,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_20_24_rrl : Q.admits grid (6,20,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_20_24_rrr : Q.admits grid (6,20,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z6_21_21_llllb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1206199142292,1303809920984,680646355262,900552419418,1186138671610,1284631880718,661468314996,881215026191⟩⟩]
theorem z6_21_21_llll : Q.admits grid (6,21,21) (⟨930,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 z6_21_21_llllb = true := by decide +kernel
def z6_21_21_lllrb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1129527961330,353728763738,1571024428788,883840773766,1115580960204,339665518266,1558452386643,870397431583⟩⟩]
theorem z6_21_21_lllr : Q.admits grid (6,21,21) (⟨931,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 z6_21_21_lllrb = true := by decide +kernel
def z6_21_21_llrlb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1129527961330,1571024428788,353728763738,883840773766,1115580960204,1558452386643,339665518266,870397431583⟩⟩]
theorem z6_21_21_llrl : Q.admits grid (6,21,21) (⟨931,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 z6_21_21_llrlb = true := by decide +kernel
def z6_21_21_llrrb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1035483550500,828281593777,828281593777,728569594580,1018157918058,811715912411,811715912411,711850883277⟩⟩]
theorem z6_21_21_llrr : Q.admits grid (6,21,21) (⟨932,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 z6_21_21_llrrb = true := by decide +kernel
theorem z6_21_21_lr : Q.admits grid (6,21,21) (⟨875,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_21_21_r : Q.admits grid (6,21,21) (⟨847,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z6_21_22_llllb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1571024428788,2113239490471,883840773766,1585637859676,1558452386643,2104965390336,870397431583,1575124008257⟩⟩]
theorem z6_21_22_llll : Q.admits grid (6,21,22) (⟨932,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 z6_21_22_llllb = true := by decide +kernel
def z6_21_22_lllrb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨828281593777,141593300766,728569594580,234418760368,811715912411,128618937106,711850883277,219653247484⟩⟩]
theorem z6_21_22_lllr : Q.admits grid (6,21,22) (⟨933,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 z6_21_22_lllrb = true := by decide +kernel
def z6_21_22_llrb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2133698565447,2368370753533,908632347644,1477092374733,2125023351139,2366647658887,896071430674,1468591566563⟩⟩]
theorem z6_21_22_llr : Q.admits grid (6,21,22) (⟨906,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.right) 0 1 z6_21_22_llrb = true := by decide +kernel
theorem z6_21_22_lr : Q.admits grid (6,21,22) (⟨877,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_21_22_r : Q.admits grid (6,21,22) (⟨849,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z6_21_23_llb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2356271758383,1728052890194,1485203468373,1605897613763,2354579187998,1750255669042,1476874184150,1614672339180⟩⟩]
theorem z6_21_23_ll : Q.admits grid (6,21,23) (⟨880,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z6_21_23_llb = true := by decide +kernel
theorem z6_21_23_lr : Q.admits grid (6,21,23) (⟨880,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_21_23_r : Q.admits grid (6,21,23) (⟨851,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z6_21_24_llllb : Bill := [⟨⟨49712579942,28063807717,49712579942,25478601395,49712579942,27472903415,49712579942,24887697093⟩,⟨3744167970725,4376599983373,2445063436961,3239471463143,3461983731341,4116831765827,2162025761145,2979077314338⟩⟩,⟨⟨31328760131,11074287101,31328760131,8655582189,31328760131,10521440264,31328760131,8102735352⟩,⟨5771683593517,5779032060432,5390459646315,5565168291498,5859575212934,5877048786551,5476707813742,5661979669528⟩⟩]
theorem z6_21_24_llll : Q.admits grid (6,21,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z6_21_24_llllb = true := by decide +kernel
def z6_21_24_lllrb : Bill := [⟨⟨22936748488,10675752031,21472591296,7747437646,22602083987,10006423028,21137926795,7078108644⟩,⟨4477594637947,5115121849217,3257383981052,4059128533776,4197582867699,4858531809218,2976709907913,3802156009429⟩⟩,⟨⟨21569628,4903232,19579396,922769,21114717,3993412,19124486,12948⟩,⟨5785874081299,5717818123359,5566439669566,5652367867875,5884031182699,5825197343220,5663377893295,5759043177731⟩⟩]
theorem z6_21_24_lllr : Q.admits grid (6,21,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 z6_21_24_lllrb = true := by decide +kernel
theorem z6_21_24_llr : Q.admits grid (6,21,24) (⟨1107,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_21_24_lrll : Q.admits grid (6,21,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_21_24_lrlr : Q.admits grid (6,21,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_21_24_lrr : Q.admits grid (6,21,24) (⟨1114,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_21_24_rll : Q.admits grid (6,21,24) (⟨1116,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_21_24_rlr : Q.admits grid (6,21,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_21_24_rrl : Q.admits grid (6,21,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_21_24_rrrl : Q.admits grid (6,21,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_21_24_rrrrlb : Bill := [⟨⟨127444386,216154830,206895127,300902287,163764725,254896524,243215466,339643981⟩,⟨37747167590984,45159381314448,37893755904994,45748537492760,36916417596151,44530948057581,37063005910161,45120104235893⟩⟩]
theorem z6_21_24_rrrrl : Q.admits grid (6,21,24) (⟨1165,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 z6_21_24_rrrrlb = true := by decide +kernel
theorem z6_21_24_rrrrrl : Q.admits grid (6,21,24) (⟨1187,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_21_24_rrrrrrb : Bill := [⟨⟨268254949,313699327,347630658,395635542,304540987,351155882,383916696,433092098⟩,⟨41821146698877,45748537492760,42189018945038,46337693671072,41091555073027,45120104235893,41459427319188,45709260414206⟩⟩]
theorem z6_21_24_rrrrrr : Q.admits grid (6,21,24) (⟨1187,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 z6_21_24_rrrrrrb = true := by decide +kernel
def z6_22_22_llllb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨728569594580,234418760368,234418760368,82642970158,711850883277,219653247484,219653247484,66931428813⟩⟩]
theorem z6_22_22_llll : Q.admits grid (6,22,22) (⟨934,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 z6_22_22_llllb = true := by decide +kernel
theorem z6_22_22_lllr : Q.admits grid (6,22,22) (⟨935,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_22_22_llr : Q.admits grid (6,22,22) (⟨908,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_22_22_lr : Q.admits grid (6,22,22) (⟨879,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_22_22_r : Q.admits grid (6,22,22) (⟨851,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z6_22_23_llllb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1476249556778,1690885490036,487314655335,973210630928,1469090589631,1689814988069,477406434518,967054041060⟩⟩]
theorem z6_22_23_llll : Q.admits grid (6,22,23) (⟨937,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 z6_22_23_llllb = true := by decide +kernel
theorem z6_22_23_lllrl : Q.admits grid (6,22,23) (⟨965,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_22_23_lllrrb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨790008120108,977685371487,-266400207641,42905927969,782283671465,971972503761,-275783601008,34502252047⟩⟩]
theorem z6_22_23_lllrr : Q.admits grid (6,22,23) (⟨966,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 z6_22_23_lllrrb = true := by decide +kernel
def z6_22_23_llrb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1677480186485,1570649689086,-12495657799,408416152301,1676429996656,1577965951189,-21360969510,403315750425⟩⟩,⟨⟨760131191,49712579942,760131191,49712579942,760131191,49712579942,760131191,49712579942⟩,⟨1542108249787,2142742722869,-357527859871,357972824597,1497400225411,2098410433882,-400797251913,314371711831⟩⟩,⟨⟨479033029,31328760131,479033029,31328760131,479033029,31328760131,479033029,31328760131⟩,⟨5085977284241,5349961478575,3484931792038,4049083170147,5107821222373,5372787284502,3510535149157,4073819678135⟩⟩]
theorem z6_22_23_llr : Q.admits grid (6,22,23) (⟨910,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 2 Cell.right) 0 1 z6_22_23_llrb = true := by decide +kernel
theorem z6_22_23_lr : Q.admits grid (6,22,23) (⟨881,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_22_23_r : Q.admits grid (6,22,23) (⟨853,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
