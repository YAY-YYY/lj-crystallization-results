import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z16_21_24_lll : Q.admits grid (16,21,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_21_24_llr : Q.admits grid (16,21,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_21_24_lr : Q.admits grid (16,21,24) (⟨1106,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rl : Q.admits grid (16,21,24) (⟨1112,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrll : Q.admits grid (16,21,24) (⟨1157,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrlrl : Q.admits grid (16,21,24) (⟨1179,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrlrr : Q.admits grid (16,21,24) (⟨1179,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrrl : Q.admits grid (16,21,24) (⟨1159,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrrrlll : Q.admits grid (16,21,24) (⟨1222,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrrrllrll : Q.admits grid (16,21,24) (⟨1265,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrrrllrlr : Q.admits grid (16,21,24) (⟨1265,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrrrllrr : Q.admits grid (16,21,24) (⟨1244,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrrrlr : Q.admits grid (16,21,24) (⟨1202,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_21_24_rrrrr : Q.admits grid (16,21,24) (⟨1181,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_22_22_ : Q.admits grid (16,22,22) (⟨827,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_22_23_ : Q.admits grid (16,22,23) (⟨829,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_22_24_lll : Q.admits grid (16,22,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_22_24_llr : Q.admits grid (16,22,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_22_24_lr : Q.admits grid (16,22,24) (⟨1109,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_22_24_rl : Q.admits grid (16,22,24) (⟨1115,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_22_24_rrll : Q.admits grid (16,22,24) (⟨1160,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_22_24_rrlrl : Q.admits grid (16,22,24) (⟨1181,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_22_24_rrlrrl : Q.admits grid (16,22,24) (⟨1203,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_22_24_rrlrrr : Q.admits grid (16,22,24) (⟨1203,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_22_24_rrrl : Q.admits grid (16,22,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_22_24_rrrr : Q.admits grid (16,22,24) (⟨1163,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_23_23_ : Q.admits grid (16,23,23) (⟨831,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_23_24_lll : Q.admits grid (16,23,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_23_24_llr : Q.admits grid (16,23,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_23_24_lrl : Q.admits grid (16,23,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_23_24_lrr : Q.admits grid (16,23,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_23_24_rll : Q.admits grid (16,23,24) (⟨1137,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_23_24_rlr : Q.admits grid (16,23,24) (⟨1139,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_23_24_rrll : Q.admits grid (16,23,24) (⟨1163,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_23_24_rrlr : Q.admits grid (16,23,24) (⟨1165,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_23_24_rrrl : Q.admits grid (16,23,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_23_24_rrrr : Q.admits grid (16,23,24) (⟨1165,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_17_17_ : Q.admits grid (17,17,17) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_17_18_ : Q.admits grid (17,17,18) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_17_19_ : Q.admits grid (17,17,19) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_17_20_ : Q.admits grid (17,17,20) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_17_21_ : Q.admits grid (17,17,21) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_17_22_ : Q.admits grid (17,17,22) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_17_23_ : Q.admits grid (17,17,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_17_24_ll : Q.admits grid (17,17,24) (⟨1096,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_lrll : Q.admits grid (17,17,24) (⟨1143,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_lrlr : Q.admits grid (17,17,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_17_24_lrrl : Q.admits grid (17,17,24) (⟨1146,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_lrrr : Q.admits grid (17,17,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rll : Q.admits grid (17,17,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rlrl : Q.admits grid (17,17,24) (⟨1151,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rlrrl : Q.admits grid (17,17,24) (⟨1173,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rlrrrl : Q.admits grid (17,17,24) (⟨1195,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rlrrrrl : Q.admits grid (17,17,24) (⟨1216,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rlrrrrr : Q.admits grid (17,17,24) (⟨1216,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rrl : Q.admits grid (17,17,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rrrl : Q.admits grid (17,17,24) (⟨1156,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rrrrl : Q.admits grid (17,17,24) (⟨1178,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rrrrrl : Q.admits grid (17,17,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rrrrrrl : Q.admits grid (17,17,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rrrrrrrl : Q.admits grid (17,17,24) (⟨1241,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rrrrrrrrl : Q.admits grid (17,17,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rrrrrrrrrl : Q.admits grid (17,17,24) (⟨1283,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_17_24_rrrrrrrrrr : Q.admits grid (17,17,24) (⟨1284,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_18_ : Q.admits grid (17,18,18) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_18_19_ : Q.admits grid (17,18,19) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_18_20_ : Q.admits grid (17,18,20) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_18_21_ll : Q.admits grid (17,18,21) (⟨879,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_21_lr : Q.admits grid (17,18,21) (⟨879,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_21_r : Q.admits grid (17,18,21) (⟨851,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_22_ll : Q.admits grid (17,18,22) (⟨881,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_22_lr : Q.admits grid (17,18,22) (⟨881,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_22_r : Q.admits grid (17,18,22) (⟨853,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_23_l : Q.admits grid (17,18,23) (⟨856,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_23_rl : Q.admits grid (17,18,23) (⟨883,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_23_rr : Q.admits grid (17,18,23) (⟨885,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
