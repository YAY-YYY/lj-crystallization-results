import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z19_20_24_lll : Q.admits grid (19,20,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_20_24_llr : Q.admits grid (19,20,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_20_24_lr : Q.admits grid (19,20,24) (⟨1109,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_20_24_rl : Q.admits grid (19,20,24) (⟨1115,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_20_24_rrl : Q.admits grid (19,20,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_20_24_rrr : Q.admits grid (19,20,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_21_21_ : Q.admits grid (19,21,21) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_21_22_ : Q.admits grid (19,21,22) (⟨827,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_21_23_ : Q.admits grid (19,21,23) (⟨829,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_21_24_ll : Q.admits grid (19,21,24) (⟨1103,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_21_24_lr : Q.admits grid (19,21,24) (⟨1111,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_21_24_rl : Q.admits grid (19,21,24) (⟨1116,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_21_24_rrl : Q.admits grid (19,21,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_21_24_rrrl : Q.admits grid (19,21,24) (⟨1164,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_21_24_rrrrll : Q.admits grid (19,21,24) (⟨1207,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_21_24_rrrrlr : Q.admits grid (19,21,24) (⟨1207,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_21_24_rrrrr : Q.admits grid (19,21,24) (⟨1185,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_22_22_ : Q.admits grid (19,22,22) (⟨829,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_22_23_ : Q.admits grid (19,22,23) (⟨831,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_22_24_lll : Q.admits grid (19,22,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_llr : Q.admits grid (19,22,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_22_24_lrl : Q.admits grid (19,22,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_lrr : Q.admits grid (19,22,24) (⟨1137,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rll : Q.admits grid (19,22,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rlr : Q.admits grid (19,22,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrl : Q.admits grid (19,22,24) (⟨1145,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrrl : Q.admits grid (19,22,24) (⟨1167,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrrrll : Q.admits grid (19,22,24) (⟨1210,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrrrlr : Q.admits grid (19,22,24) (⟨1210,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrrrrl : Q.admits grid (19,22,24) (⟨1211,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrrrrrll : Q.admits grid (19,22,24) (⟨1253,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrrrrrlrl : Q.admits grid (19,22,24) (⟨1275,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrrrrrlrr : Q.admits grid (19,22,24) (⟨1275,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrrrrrrl : Q.admits grid (19,22,24) (⟨1253,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_22_24_rrrrrrrr : Q.admits grid (19,22,24) (⟨1253,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_23_23_ : Q.admits grid (19,23,23) (⟨833,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z19_23_24_lll : Q.admits grid (19,23,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_23_24_llr : Q.admits grid (19,23,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_23_24_lrl : Q.admits grid (19,23,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_23_24_lrr : Q.admits grid (19,23,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z19_23_24_rl : Q.admits grid (19,23,24) (⟨1123,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_23_24_rrl : Q.admits grid (19,23,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_23_24_rrrl : Q.admits grid (19,23,24) (⟨1170,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_23_24_rrrrl : Q.admits grid (19,23,24) (⟨1192,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_23_24_rrrrrl : Q.admits grid (19,23,24) (⟨1213,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z19_23_24_rrrrrr : Q.admits grid (19,23,24) (⟨1214,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z20_20_20_ : Q.admits grid (20,20,20) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z20_20_21_ : Q.admits grid (20,20,21) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z20_20_22_ : Q.admits grid (20,20,22) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z20_20_23_ : Q.admits grid (20,20,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
