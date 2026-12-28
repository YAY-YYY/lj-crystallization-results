import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z22_22_22_ : Q.admits grid (22,22,22) (⟨831,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z22_22_23_ : Q.admits grid (22,22,23) (⟨833,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z22_22_24_lll : Q.admits grid (22,22,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_22_24_llrl : Q.admits grid (22,22,24) (⟨1155,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_22_24_llrr : Q.admits grid (22,22,24) (⟨1157,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z22_22_24_lrl : Q.admits grid (22,22,24) (⟨1139,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_22_24_lrr : Q.admits grid (22,22,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z22_22_24_rll : Q.admits grid (22,22,24) (⟨1145,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_22_24_rlr : Q.admits grid (22,22,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z22_22_24_rrl : Q.admits grid (22,22,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_22_24_rrrl : Q.admits grid (22,22,24) (⟨1173,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_22_24_rrrrl : Q.admits grid (22,22,24) (⟨1195,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_22_24_rrrrrl : Q.admits grid (22,22,24) (⟨1216,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_22_24_rrrrrr : Q.admits grid (22,22,24) (⟨1216,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z22_23_23_ : Q.admits grid (22,23,23) (⟨834,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z22_23_24_lll : Q.admits grid (22,23,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_23_24_llr : Q.admits grid (22,23,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z22_23_24_lrl : Q.admits grid (22,23,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_23_24_lrr : Q.admits grid (22,23,24) (⟨1145,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z22_23_24_rll : Q.admits grid (22,23,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_23_24_rlr : Q.admits grid (22,23,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z22_23_24_rrl : Q.admits grid (22,23,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_23_24_rrrl : Q.admits grid (22,23,24) (⟨1175,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_23_24_rrrrl : Q.admits grid (22,23,24) (⟨1197,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_23_24_rrrrrl : Q.admits grid (22,23,24) (⟨1219,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z22_23_24_rrrrrr : Q.admits grid (22,23,24) (⟨1219,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z23_23_23_ : Q.admits grid (23,23,23) (⟨836,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z23_23_24_lll : Q.admits grid (23,23,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z23_23_24_llr : Q.admits grid (23,23,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z23_23_24_lrl : Q.admits grid (23,23,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z23_23_24_lrr : Q.admits grid (23,23,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z23_23_24_rll : Q.admits grid (23,23,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z23_23_24_rlr : Q.admits grid (23,23,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z23_23_24_rrl : Q.admits grid (23,23,24) (⟨1155,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z23_23_24_rrrl : Q.admits grid (23,23,24) (⟨1178,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z23_23_24_rrrrl : Q.admits grid (23,23,24) (⟨1200,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z23_23_24_rrrrr : Q.admits grid (23,23,24) (⟨1200,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
