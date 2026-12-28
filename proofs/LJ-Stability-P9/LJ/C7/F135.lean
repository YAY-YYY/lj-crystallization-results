import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z18_20_20_ : Q.admits grid (18,20,20) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_20_21_ : Q.admits grid (18,20,21) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_20_22_ : Q.admits grid (18,20,22) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_20_23_ : Q.admits grid (18,20,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_20_24_lll : Q.admits grid (18,20,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_20_24_llr : Q.admits grid (18,20,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_20_24_lr : Q.admits grid (18,20,24) (⟨1108,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_20_24_rl : Q.admits grid (18,20,24) (⟨1114,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_20_24_rrl : Q.admits grid (18,20,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_20_24_rrr : Q.admits grid (18,20,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_21_21_ : Q.admits grid (18,21,21) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_21_22_ : Q.admits grid (18,21,22) (⟨827,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_21_23_ : Q.admits grid (18,21,23) (⟨829,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_21_24_lll : Q.admits grid (18,21,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_21_24_llr : Q.admits grid (18,21,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_21_24_lr : Q.admits grid (18,21,24) (⟨1110,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_21_24_rl : Q.admits grid (18,21,24) (⟨1115,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_21_24_rrl : Q.admits grid (18,21,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_21_24_rrrl : Q.admits grid (18,21,24) (⟨1163,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_21_24_rrrrl : Q.admits grid (18,21,24) (⟨1185,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_21_24_rrrrrl : Q.admits grid (18,21,24) (⟨1205,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_21_24_rrrrrr : Q.admits grid (18,21,24) (⟨1206,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_22_22_ : Q.admits grid (18,22,22) (⟨829,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_22_23_ : Q.admits grid (18,22,23) (⟨831,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_22_24_lll : Q.admits grid (18,22,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_llr : Q.admits grid (18,22,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_22_24_lrl : Q.admits grid (18,22,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_lrr : Q.admits grid (18,22,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rll : Q.admits grid (18,22,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rlr : Q.admits grid (18,22,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrl : Q.admits grid (18,22,24) (⟨1143,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrl : Q.admits grid (18,22,24) (⟨1166,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrrll : Q.admits grid (18,22,24) (⟨1209,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrrlrl : Q.admits grid (18,22,24) (⟨1229,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrrlrr : Q.admits grid (18,22,24) (⟨1230,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrrrl : Q.admits grid (18,22,24) (⟨1209,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrrrrl : Q.admits grid (18,22,24) (⟨1230,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrrrrrl : Q.admits grid (18,22,24) (⟨1252,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrrrrrrl : Q.admits grid (18,22,24) (⟨1273,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrrrrrrrl : Q.admits grid (18,22,24) (⟨1294,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_22_24_rrrrrrrrrr : Q.admits grid (18,22,24) (⟨1294,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_23_23_ : Q.admits grid (18,23,23) (⟨832,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_23_24_lll : Q.admits grid (18,23,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_23_24_llr : Q.admits grid (18,23,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_23_24_lrl : Q.admits grid (18,23,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_23_24_lrr : Q.admits grid (18,23,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rll : Q.admits grid (18,23,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rlr : Q.admits grid (18,23,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rrl : Q.admits grid (18,23,24) (⟨1146,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rrrl : Q.admits grid (18,23,24) (⟨1169,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rrrrll : Q.admits grid (18,23,24) (⟨1212,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rrrrlrl : Q.admits grid (18,23,24) (⟨1233,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rrrrlrrll : Q.admits grid (18,23,24) (⟨1275,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rrrrlrrlrl : Q.admits grid (18,23,24) (⟨1296,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rrrrlrrlrr : Q.admits grid (18,23,24) (⟨1296,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rrrrlrrr : Q.admits grid (18,23,24) (⟨1254,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_23_24_rrrrr : Q.admits grid (18,23,24) (⟨1190,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_19_19_ : Q.admits grid (19,19,19) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_19_20_ : Q.admits grid (19,19,20) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_19_21_ : Q.admits grid (19,19,21) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_19_22_ : Q.admits grid (19,19,22) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_19_23_ : Q.admits grid (19,19,23) (⟨829,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_19_24_lll : Q.admits grid (19,19,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_19_24_llr : Q.admits grid (19,19,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_19_24_lr : Q.admits grid (19,19,24) (⟨1109,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_19_24_rl : Q.admits grid (19,19,24) (⟨1115,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_19_24_rrl : Q.admits grid (19,19,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_19_24_rrrl : Q.admits grid (19,19,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_19_24_rrrrlll : Q.admits grid (19,19,24) (⟨1226,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_19_24_rrrrllr : Q.admits grid (19,19,24) (⟨1227,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_19_24_rrrrlr : Q.admits grid (19,19,24) (⟨1205,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_19_24_rrrrr : Q.admits grid (19,19,24) (⟨1184,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_20_20_ : Q.admits grid (19,20,20) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_20_21_ : Q.admits grid (19,20,21) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_20_22_ : Q.admits grid (19,20,22) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_20_23_ : Q.admits grid (19,20,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
