import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z17_21_24_lll : Q.admits grid (17,21,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_21_24_llr : Q.admits grid (17,21,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_21_24_lr : Q.admits grid (17,21,24) (⟨1108,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rl : Q.admits grid (17,21,24) (⟨1114,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rrl : Q.admits grid (17,21,24) (⟨1139,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rrrl : Q.admits grid (17,21,24) (⟨1161,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rrrrllllll : Q.admits grid (17,21,24) (⟨1287,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rrrrlllllr : Q.admits grid (17,21,24) (⟨1287,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rrrrllllr : Q.admits grid (17,21,24) (⟨1267,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rrrrlllr : Q.admits grid (17,21,24) (⟨1246,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rrrrllr : Q.admits grid (17,21,24) (⟨1225,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rrrrlr : Q.admits grid (17,21,24) (⟨1205,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_21_24_rrrrr : Q.admits grid (17,21,24) (⟨1183,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_22_22_ : Q.admits grid (17,22,22) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_22_23_ : Q.admits grid (17,22,23) (⟨830,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_22_24_lll : Q.admits grid (17,22,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_22_24_llr : Q.admits grid (17,22,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_22_24_lrl : Q.admits grid (17,22,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_22_24_lrr : Q.admits grid (17,22,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_22_24_rll : Q.admits grid (17,22,24) (⟨1137,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_22_24_rlr : Q.admits grid (17,22,24) (⟨1139,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_22_24_rrl : Q.admits grid (17,22,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_22_24_rrrl : Q.admits grid (17,22,24) (⟨1164,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_22_24_rrrr : Q.admits grid (17,22,24) (⟨1165,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_23_23_ : Q.admits grid (17,23,23) (⟨832,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_23_24_lll : Q.admits grid (17,23,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_23_24_llr : Q.admits grid (17,23,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_23_24_lrl : Q.admits grid (17,23,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_23_24_lrr : Q.admits grid (17,23,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_23_24_rll : Q.admits grid (17,23,24) (⟨1139,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_23_24_rlr : Q.admits grid (17,23,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_23_24_rrl : Q.admits grid (17,23,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_23_24_rrrl : Q.admits grid (17,23,24) (⟨1167,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_23_24_rrrr : Q.admits grid (17,23,24) (⟨1168,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_18_ : Q.admits grid (18,18,18) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_18_19_ : Q.admits grid (18,18,19) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_18_20_ : Q.admits grid (18,18,20) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_18_21_ll : Q.admits grid (18,18,21) (⟨879,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_21_lr : Q.admits grid (18,18,21) (⟨879,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_21_r : Q.admits grid (18,18,21) (⟨852,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_22_ll : Q.admits grid (18,18,22) (⟨882,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_22_lr : Q.admits grid (18,18,22) (⟨882,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_22_r : Q.admits grid (18,18,22) (⟨854,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_23_ : Q.admits grid (18,18,23) (⟨829,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_18_24_lll : Q.admits grid (18,18,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_24_llr : Q.admits grid (18,18,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_24_lrl : Q.admits grid (18,18,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_24_lrr : Q.admits grid (18,18,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rll : Q.admits grid (18,18,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rlr : Q.admits grid (18,18,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrl : Q.admits grid (18,18,24) (⟨1137,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrl : Q.admits grid (18,18,24) (⟨1159,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrrlll : Q.admits grid (18,18,24) (⟨1223,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrrllrlll : Q.admits grid (18,18,24) (⟨1286,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrrllrllr : Q.admits grid (18,18,24) (⟨1287,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrrllrlr : Q.admits grid (18,18,24) (⟨1266,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrrllrr : Q.admits grid (18,18,24) (⟨1245,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrrlr : Q.admits grid (18,18,24) (⟨1202,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrrrl : Q.admits grid (18,18,24) (⟨1202,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrrrrl : Q.admits grid (18,18,24) (⟨1223,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_18_24_rrrrrrr : Q.admits grid (18,18,24) (⟨1224,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_19_19_ : Q.admits grid (18,19,19) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_19_20_ : Q.admits grid (18,19,20) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_19_21_ : Q.admits grid (18,19,21) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_19_22_ : Q.admits grid (18,19,22) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_19_23_ : Q.admits grid (18,19,23) (⟨829,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z18_19_24_lll : Q.admits grid (18,19,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_19_24_llr : Q.admits grid (18,19,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_19_24_lrl : Q.admits grid (18,19,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_19_24_lrr : Q.admits grid (18,19,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_19_24_rll : Q.admits grid (18,19,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_19_24_rlr : Q.admits grid (18,19,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_19_24_rrl : Q.admits grid (18,19,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_19_24_rrrl : Q.admits grid (18,19,24) (⟨1161,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_19_24_rrrrl : Q.admits grid (18,19,24) (⟨1182,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_19_24_rrrrrll : Q.admits grid (18,19,24) (⟨1225,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z18_19_24_rrrrrlr : Q.admits grid (18,19,24) (⟨1225,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z18_19_24_rrrrrr : Q.admits grid (18,19,24) (⟨1204,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
