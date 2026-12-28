import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z14_15_24_l : Q.admits grid (14,15,24) (⟨1069,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_15_24_rll : Q.admits grid (14,15,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_15_24_rlr : Q.admits grid (14,15,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_15_24_rr : Q.admits grid (14,15,24) (⟨1103,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_16_16_ : Q.admits grid (14,16,16) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_16_17_ : Q.admits grid (14,16,17) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_16_18_ : Q.admits grid (14,16,18) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_16_19_ : Q.admits grid (14,16,19) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_16_20_ : Q.admits grid (14,16,20) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_16_21_ : Q.admits grid (14,16,21) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_16_22_ : Q.admits grid (14,16,22) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_16_23_ : Q.admits grid (14,16,23) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_16_24_l : Q.admits grid (14,16,24) (⟨1069,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_16_24_rll : Q.admits grid (14,16,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_16_24_rlr : Q.admits grid (14,16,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_16_24_rr : Q.admits grid (14,16,24) (⟨1104,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_17_17_ : Q.admits grid (14,17,17) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_17_18_ : Q.admits grid (14,17,18) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_17_19_ : Q.admits grid (14,17,19) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_17_20_ : Q.admits grid (14,17,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_17_21_ : Q.admits grid (14,17,21) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_17_22_ : Q.admits grid (14,17,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_17_23_ : Q.admits grid (14,17,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_17_24_ll : Q.admits grid (14,17,24) (⟨1088,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_17_24_lrl : Q.admits grid (14,17,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_17_24_lrr : Q.admits grid (14,17,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_17_24_rll : Q.admits grid (14,17,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_17_24_rlr : Q.admits grid (14,17,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_17_24_rr : Q.admits grid (14,17,24) (⟨1106,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_18_18_ : Q.admits grid (14,18,18) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_18_19_ : Q.admits grid (14,18,19) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_18_20_ : Q.admits grid (14,18,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_18_21_ : Q.admits grid (14,18,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_18_22_ : Q.admits grid (14,18,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_18_23_ : Q.admits grid (14,18,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_18_24_ll : Q.admits grid (14,18,24) (⟨1090,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_18_24_lrl : Q.admits grid (14,18,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_18_24_lrr : Q.admits grid (14,18,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_18_24_rl : Q.admits grid (14,18,24) (⟨1103,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_18_24_rr : Q.admits grid (14,18,24) (⟨1108,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_19_19_ : Q.admits grid (14,19,19) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_19_20_ : Q.admits grid (14,19,20) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_19_21_ : Q.admits grid (14,19,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_19_22_ : Q.admits grid (14,19,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_19_23_ : Q.admits grid (14,19,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_19_24_l : Q.admits grid (14,19,24) (⟨1075,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_19_24_rl : Q.admits grid (14,19,24) (⟨1105,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_19_24_rrl : Q.admits grid (14,19,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_19_24_rrr : Q.admits grid (14,19,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_20_20_ : Q.admits grid (14,20,20) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_20_21_ : Q.admits grid (14,20,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_20_22_ : Q.admits grid (14,20,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_20_23_ : Q.admits grid (14,20,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z14_20_24_lllllb : Bill := [⟨⟨3753065,1812669,3753065,1696912,3753065,1754790,3753065,1639034⟩,⟨3057421272307,3498655422009,1695778653066,2204944700956,2889714830281,3352085237650,1535520696117,2065465880969⟩⟩,⟨⟨31328760131,15137723186,31328760131,14171828655,31328760131,14654775921,31328760131,13688881389⟩,⟨3889910535282,3959351521695,3879236210926,3990891176371,3526962780143,3605772009415,3523103575214,3643800029792⟩⟩]
theorem z14_20_24_lllll : Q.admits grid (14,20,24) (⟨1152,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z14_20_24_lllllb = true := by decide +kernel
theorem z14_20_24_llllr : Q.admits grid (14,20,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_20_24_lllr : Q.admits grid (14,20,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_20_24_llr : Q.admits grid (14,20,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_20_24_lr : Q.admits grid (14,20,24) (⟨1099,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_20_24_rl : Q.admits grid (14,20,24) (⟨1105,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_20_24_rrl : Q.admits grid (14,20,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_20_24_rrr : Q.admits grid (14,20,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_21_21_ : Q.admits grid (14,21,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_21_22_ : Q.admits grid (14,21,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_21_23_ : Q.admits grid (14,21,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z14_21_24_lllllb : Bill := [⟨⟨3753065,1697299,3753065,1532131,3753065,1638310,3753065,1473142⟩,⟨1508121211213,1867087334315,-26742960874,407037283027,1398560599962,1772460177651,-126826506091,321397646772⟩⟩,⟨⟨31328760131,14175054712,31328760131,12796859877,31328760131,13682842271,31328760131,12304647436⟩,⟨3877868365681,3986890945845,3692555228400,3867998039927,3528205559510,3646167525194,3354778785346,3538546982549⟩⟩]
theorem z14_21_24_lllll : Q.admits grid (14,21,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z14_21_24_lllllb = true := by decide +kernel
theorem z14_21_24_llllr : Q.admits grid (14,21,24) (⟨1154,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_21_24_lllr : Q.admits grid (14,21,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_21_24_llr : Q.admits grid (14,21,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_21_24_lr : Q.admits grid (14,21,24) (⟨1101,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_21_24_rll : Q.admits grid (14,21,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_21_24_rlr : Q.admits grid (14,21,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_21_24_rrl : Q.admits grid (14,21,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_21_24_rrr : Q.admits grid (14,21,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_22_22_ : Q.admits grid (14,22,22) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_22_23_ : Q.admits grid (14,22,23) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
