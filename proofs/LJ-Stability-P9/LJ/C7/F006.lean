import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z0_5_16_ : Q.admits grid (0,5,16) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_17_ : Q.admits grid (0,5,17) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_18_ : Q.admits grid (0,5,18) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_19_ : Q.admits grid (0,5,19) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_20_ : Q.admits grid (0,5,20) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_21_ : Q.admits grid (0,5,21) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_22_ : Q.admits grid (0,5,22) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_5_23_ : Q.admits grid (0,5,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_5_24_ : Q.admits grid (0,5,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_6_6_ : Q.admits grid (0,6,6) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_7_ : Q.admits grid (0,6,7) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_8_ : Q.admits grid (0,6,8) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_9_ : Q.admits grid (0,6,9) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_10_ : Q.admits grid (0,6,10) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_11_ : Q.admits grid (0,6,11) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_12_ : Q.admits grid (0,6,12) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_13_ : Q.admits grid (0,6,13) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_14_ : Q.admits grid (0,6,14) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_15_ : Q.admits grid (0,6,15) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_16_ : Q.admits grid (0,6,16) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_17_ : Q.admits grid (0,6,17) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_18_ : Q.admits grid (0,6,18) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_19_ : Q.admits grid (0,6,19) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_20_ : Q.admits grid (0,6,20) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_21_ : Q.admits grid (0,6,21) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_6_22_l : Q.admits grid (0,6,22) (⟨864,29⟩ : Cfg) (chop cube 2 Cell.left) 20394527016217136565742021200612767596414434079816255967763190417928703385784640604750004153224339575034666206755553513607637228233215864747762680053710937500000000000000000000000000000000000000000000000 59147723 [] = true := by decide +kernel
theorem z0_6_22_r : Q.admits grid (0,6,22) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z0_6_23_ : Q.admits grid (0,6,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_6_24_ : Q.admits grid (0,6,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_7_7_ : Q.admits grid (0,7,7) (⟨780,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_8_ : Q.admits grid (0,7,8) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_9_ : Q.admits grid (0,7,9) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_10_ : Q.admits grid (0,7,10) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_11_ : Q.admits grid (0,7,11) (⟨789,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_12_ : Q.admits grid (0,7,12) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_13_ : Q.admits grid (0,7,13) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_14_ : Q.admits grid (0,7,14) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_15_ : Q.admits grid (0,7,15) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_16_ : Q.admits grid (0,7,16) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_17_ : Q.admits grid (0,7,17) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_18_ : Q.admits grid (0,7,18) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_19_ : Q.admits grid (0,7,19) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_20_ : Q.admits grid (0,7,20) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_21_ : Q.admits grid (0,7,21) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_7_22_l : Q.admits grid (0,7,22) (⟨838,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z0_7_22_r : Q.admits grid (0,7,22) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z0_7_23_ : Q.admits grid (0,7,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_7_24_ : Q.admits grid (0,7,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_8_8_ : Q.admits grid (0,8,8) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_9_ : Q.admits grid (0,8,9) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_10_ : Q.admits grid (0,8,10) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_11_ : Q.admits grid (0,8,11) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_12_ : Q.admits grid (0,8,12) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_13_ : Q.admits grid (0,8,13) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_14_ : Q.admits grid (0,8,14) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_15_ : Q.admits grid (0,8,15) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_16_ : Q.admits grid (0,8,16) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_17_ : Q.admits grid (0,8,17) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_18_ : Q.admits grid (0,8,18) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_19_ : Q.admits grid (0,8,19) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_20_ : Q.admits grid (0,8,20) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_21_ : Q.admits grid (0,8,21) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_22_ : Q.admits grid (0,8,22) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_8_23_ : Q.admits grid (0,8,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_8_24_ : Q.admits grid (0,8,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_9_9_ : Q.admits grid (0,9,9) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_10_ : Q.admits grid (0,9,10) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_11_ : Q.admits grid (0,9,11) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_12_ : Q.admits grid (0,9,12) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_13_ : Q.admits grid (0,9,13) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_14_ : Q.admits grid (0,9,14) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_15_ : Q.admits grid (0,9,15) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_16_ : Q.admits grid (0,9,16) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_17_ : Q.admits grid (0,9,17) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_18_ : Q.admits grid (0,9,18) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_19_ : Q.admits grid (0,9,19) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_20_ : Q.admits grid (0,9,20) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_9_21_ : Q.admits grid (0,9,21) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
