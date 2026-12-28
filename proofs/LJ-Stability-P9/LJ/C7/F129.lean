import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z14_22_24_llll : Q.admits grid (14,22,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_22_24_lllr : Q.admits grid (14,22,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_22_24_llr : Q.admits grid (14,22,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_22_24_lr : Q.admits grid (14,22,24) (⟨1104,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_22_24_rll : Q.admits grid (14,22,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_22_24_rlr : Q.admits grid (14,22,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_22_24_rrl : Q.admits grid (14,22,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_22_24_rrr : Q.admits grid (14,22,24) (⟨1137,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_23_23_ : Q.admits grid (14,23,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_23_24_lll : Q.admits grid (14,23,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_23_24_llr : Q.admits grid (14,23,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_23_24_lrl : Q.admits grid (14,23,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_23_24_lrrl : Q.admits grid (14,23,24) (⟨1159,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_23_24_lrrr : Q.admits grid (14,23,24) (⟨1161,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_23_24_rl : Q.admits grid (14,23,24) (⟨1104,22⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_23_24_rrl : Q.admits grid (14,23,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_23_24_rrr : Q.admits grid (14,23,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_15_15_ : Q.admits grid (15,15,15) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_15_16_ : Q.admits grid (15,15,16) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_15_17_ : Q.admits grid (15,15,17) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_15_18_ : Q.admits grid (15,15,18) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_15_19_ : Q.admits grid (15,15,19) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_15_20_ : Q.admits grid (15,15,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_15_21_ : Q.admits grid (15,15,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_15_22_ : Q.admits grid (15,15,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_15_23_ : Q.admits grid (15,15,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_15_24_l : Q.admits grid (15,15,24) (⟨1070,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_15_24_rll : Q.admits grid (15,15,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_15_24_rlr : Q.admits grid (15,15,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_15_24_rr : Q.admits grid (15,15,24) (⟨1105,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_16_16_ : Q.admits grid (15,16,16) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_16_17_ : Q.admits grid (15,16,17) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_16_18_ : Q.admits grid (15,16,18) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_16_19_ : Q.admits grid (15,16,19) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_16_20_ : Q.admits grid (15,16,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_16_21_ : Q.admits grid (15,16,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_16_22_ : Q.admits grid (15,16,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_16_23_ : Q.admits grid (15,16,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_16_24_l : Q.admits grid (15,16,24) (⟨1072,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_16_24_rll : Q.admits grid (15,16,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_16_24_rlr : Q.admits grid (15,16,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_16_24_rr : Q.admits grid (15,16,24) (⟨1107,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_17_17_ : Q.admits grid (15,17,17) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_17_18_ : Q.admits grid (15,17,18) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_17_19_ : Q.admits grid (15,17,19) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_17_20_ : Q.admits grid (15,17,20) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_17_21_ : Q.admits grid (15,17,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_17_22_ : Q.admits grid (15,17,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_17_23_ : Q.admits grid (15,17,23) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_17_24_ll : Q.admits grid (15,17,24) (⟨1091,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_17_24_lrl : Q.admits grid (15,17,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_17_24_lrr : Q.admits grid (15,17,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_17_24_rll : Q.admits grid (15,17,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_17_24_rlr : Q.admits grid (15,17,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_17_24_rr : Q.admits grid (15,17,24) (⟨1108,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_18_18_ : Q.admits grid (15,18,18) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_18_19_ : Q.admits grid (15,18,19) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_18_20_ : Q.admits grid (15,18,20) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_18_21_l : Q.admits grid (15,18,21) (⟨847,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_18_21_r : Q.admits grid (15,18,21) (⟨847,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_18_22_l : Q.admits grid (15,18,22) (⟨850,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_18_22_r : Q.admits grid (15,18,22) (⟨850,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_18_23_ : Q.admits grid (15,18,23) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_18_24_ll : Q.admits grid (15,18,24) (⟨1092,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_18_24_lrl : Q.admits grid (15,18,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_18_24_lrr : Q.admits grid (15,18,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_18_24_rl : Q.admits grid (15,18,24) (⟨1105,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_18_24_rr : Q.admits grid (15,18,24) (⟨1109,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_19_19_ : Q.admits grid (15,19,19) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_19_20_ : Q.admits grid (15,19,20) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_19_21_ : Q.admits grid (15,19,21) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_19_22_ : Q.admits grid (15,19,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_19_23_ : Q.admits grid (15,19,23) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
