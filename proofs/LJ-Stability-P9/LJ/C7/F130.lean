import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z15_19_24_ll : Q.admits grid (15,19,24) (⟨1093,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_19_24_lrl : Q.admits grid (15,19,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_19_24_lrr : Q.admits grid (15,19,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_19_24_rl : Q.admits grid (15,19,24) (⟨1105,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_19_24_rrl : Q.admits grid (15,19,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_19_24_rrr : Q.admits grid (15,19,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_20_20_ : Q.admits grid (15,20,20) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_20_21_ : Q.admits grid (15,20,21) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_20_22_ : Q.admits grid (15,20,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_20_23_ : Q.admits grid (15,20,23) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_20_24_l : Q.admits grid (15,20,24) (⟨1077,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_20_24_rl : Q.admits grid (15,20,24) (⟨1107,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_20_24_rrll : Q.admits grid (15,20,24) (⟨1152,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_20_24_rrlrl : Q.admits grid (15,20,24) (⟨1174,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_20_24_rrlrr : Q.admits grid (15,20,24) (⟨1174,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_20_24_rrr : Q.admits grid (15,20,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_21_21_ : Q.admits grid (15,21,21) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_21_22_ : Q.admits grid (15,21,22) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_21_23_ : Q.admits grid (15,21,23) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_21_24_ll : Q.admits grid (15,21,24) (⟨1096,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_21_24_lr : Q.admits grid (15,21,24) (⟨1103,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_21_24_rll : Q.admits grid (15,21,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_21_24_rlr : Q.admits grid (15,21,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_21_24_rrll : Q.admits grid (15,21,24) (⟨1154,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_21_24_rrlrl : Q.admits grid (15,21,24) (⟨1176,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_21_24_rrlrr : Q.admits grid (15,21,24) (⟨1176,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_21_24_rrr : Q.admits grid (15,21,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_22_22_ : Q.admits grid (15,22,22) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_22_23_ : Q.admits grid (15,22,23) (⟨827,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_22_24_ll : Q.admits grid (15,22,24) (⟨1099,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_22_24_lr : Q.admits grid (15,22,24) (⟨1106,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_22_24_rll : Q.admits grid (15,22,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_22_24_rlr : Q.admits grid (15,22,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_22_24_rrll : Q.admits grid (15,22,24) (⟨1156,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_22_24_rrlrl : Q.admits grid (15,22,24) (⟨1178,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_22_24_rrlrrl : Q.admits grid (15,22,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_22_24_rrlrrr : Q.admits grid (15,22,24) (⟨1200,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_22_24_rrr : Q.admits grid (15,22,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_23_23_ : Q.admits grid (15,23,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z15_23_24_lll : Q.admits grid (15,23,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_23_24_llr : Q.admits grid (15,23,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_23_24_lrl : Q.admits grid (15,23,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_23_24_lrrl : Q.admits grid (15,23,24) (⟨1159,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_23_24_lrrr : Q.admits grid (15,23,24) (⟨1161,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z15_23_24_rl : Q.admits grid (15,23,24) (⟨1105,22⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_23_24_rrl : Q.admits grid (15,23,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_23_24_rrrl : Q.admits grid (15,23,24) (⟨1159,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z15_23_24_rrrr : Q.admits grid (15,23,24) (⟨1161,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_16_16_ : Q.admits grid (16,16,16) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_16_17_ : Q.admits grid (16,16,17) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_16_18_ : Q.admits grid (16,16,18) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_16_19_ : Q.admits grid (16,16,19) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_16_20_ : Q.admits grid (16,16,20) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_16_21_ : Q.admits grid (16,16,21) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_16_22_ : Q.admits grid (16,16,22) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_16_23_ : Q.admits grid (16,16,23) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_16_24_ll : Q.admits grid (16,16,24) (⟨1092,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_16_24_lrll : Q.admits grid (16,16,24) (⟨1139,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_16_24_lrlr : Q.admits grid (16,16,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_16_24_lrr : Q.admits grid (16,16,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_16_24_rll : Q.admits grid (16,16,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_16_24_rlr : Q.admits grid (16,16,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_16_24_rr : Q.admits grid (16,16,24) (⟨1109,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_17_17_ : Q.admits grid (16,17,17) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_17_18_ : Q.admits grid (16,17,18) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_17_19_ : Q.admits grid (16,17,19) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_17_20_ : Q.admits grid (16,17,20) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_17_21_ : Q.admits grid (16,17,21) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_17_22_ : Q.admits grid (16,17,22) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_17_23_ : Q.admits grid (16,17,23) (⟨827,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
