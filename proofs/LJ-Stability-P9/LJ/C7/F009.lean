import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z1_1_22_ : Q.admits grid (1,1,22) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_1_23_ : Q.admits grid (1,1,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_1_24_ : Q.admits grid (1,1,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_2_2_ : Q.admits grid (1,2,2) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_3_ : Q.admits grid (1,2,3) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_4_ : Q.admits grid (1,2,4) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_5_ : Q.admits grid (1,2,5) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_6_ : Q.admits grid (1,2,6) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_7_ : Q.admits grid (1,2,7) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_8_ : Q.admits grid (1,2,8) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_9_ : Q.admits grid (1,2,9) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_10_ : Q.admits grid (1,2,10) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_11_ : Q.admits grid (1,2,11) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_12_ : Q.admits grid (1,2,12) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_13_ : Q.admits grid (1,2,13) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_14_ : Q.admits grid (1,2,14) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_15_ : Q.admits grid (1,2,15) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_16_ : Q.admits grid (1,2,16) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_17_ : Q.admits grid (1,2,17) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_18_ : Q.admits grid (1,2,18) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_2_19_ : Q.admits grid (1,2,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
