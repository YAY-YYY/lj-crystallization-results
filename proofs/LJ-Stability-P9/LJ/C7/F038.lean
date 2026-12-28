import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z4_4_22_ll : Q.admits grid (4,4,22) (⟨869,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_lr : Q.admits grid (4,4,22) (⟨870,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlll : Q.admits grid (4,4,22) (⟨927,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rllrl : Q.admits grid (4,4,22) (⟨954,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rllrr : Q.admits grid (4,4,22) (⟨954,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrlll : Q.admits grid (4,4,22) (⟨984,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrllrl : Q.admits grid (4,4,22) (⟨1012,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrllrrl : Q.admits grid (4,4,22) (⟨1039,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrllrrrl : Q.admits grid (4,4,22) (⟨1066,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 1 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrllrrrrl : Q.admits grid (4,4,22) (⟨1094,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrllrrrrr : Q.admits grid (4,4,22) (⟨1094,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrlrl : Q.admits grid (4,4,22) (⟨984,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.left) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrlrr : Q.admits grid (4,4,22) (⟨983,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.left) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrlll : Q.admits grid (4,4,22) (⟨1011,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrllrl : Q.admits grid (4,4,22) (⟨1038,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrllrrl : Q.admits grid (4,4,22) (⟨1066,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrllrrrl : Q.admits grid (4,4,22) (⟨1094,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrllrrrr : Q.admits grid (4,4,22) (⟨1094,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrlrl : Q.admits grid (4,4,22) (⟨1011,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrlrrl : Q.admits grid (4,4,22) (⟨1039,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrlrrr : Q.admits grid (4,4,22) (⟨1038,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrrll : Q.admits grid (4,4,22) (⟨1010,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrrlr : Q.admits grid (4,4,22) (⟨1010,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrrrll : Q.admits grid (4,4,22) (⟨1039,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrrrlrl : Q.admits grid (4,4,22) (⟨1066,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrrrlrr : Q.admits grid (4,4,22) (⟨1066,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrrrrll : Q.admits grid (4,4,22) (⟨1066,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrrrrlr : Q.admits grid (4,4,22) (⟨1066,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rlrrrrrr : Q.admits grid (4,4,22) (⟨1038,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_22_rr : Q.admits grid (4,4,22) (⟨872,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_4_23_ : Q.admits grid (4,4,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z4_4_24_ : Q.admits grid (4,4,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
end LJ.C7
