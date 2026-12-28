import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z7_22_24_l : Q.admits grid (7,22,24) (⟨1071,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_22_24_rl : Q.admits grid (7,22,24) (⟨1101,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_22_24_rr : Q.admits grid (7,22,24) (⟨1105,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_23_23_ : Q.admits grid (7,23,23) (⟨827,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_23_24_ll : Q.admits grid (7,23,24) (⟨1095,22⟩ : Cfg) (chop (chop cube 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_23_24_lrl : Q.admits grid (7,23,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_23_24_lrr : Q.admits grid (7,23,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_23_24_rl : Q.admits grid (7,23,24) (⟨1094,22⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_23_24_rr : Q.admits grid (7,23,24) (⟨1106,22⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z8_8_8_ : Q.admits grid (8,8,8) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_9_ : Q.admits grid (8,8,9) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_10_ : Q.admits grid (8,8,10) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_11_ : Q.admits grid (8,8,11) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_12_ : Q.admits grid (8,8,12) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_13_ : Q.admits grid (8,8,13) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_14_ : Q.admits grid (8,8,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_15_ : Q.admits grid (8,8,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_16_ : Q.admits grid (8,8,16) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_17_ : Q.admits grid (8,8,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_18_ : Q.admits grid (8,8,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_19_ : Q.admits grid (8,8,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_20_ : Q.admits grid (8,8,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_21_ : Q.admits grid (8,8,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_22_ : Q.admits grid (8,8,22) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_23_ : Q.admits grid (8,8,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_8_24_ : Q.admits grid (8,8,24) (⟨1036,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_9_ : Q.admits grid (8,9,9) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_10_ : Q.admits grid (8,9,10) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_11_ : Q.admits grid (8,9,11) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_12_ : Q.admits grid (8,9,12) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_13_ : Q.admits grid (8,9,13) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_14_ : Q.admits grid (8,9,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_15_ : Q.admits grid (8,9,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_16_ : Q.admits grid (8,9,16) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_17_ : Q.admits grid (8,9,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_18_ : Q.admits grid (8,9,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_19_ : Q.admits grid (8,9,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_20_ : Q.admits grid (8,9,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_21_ : Q.admits grid (8,9,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_22_ : Q.admits grid (8,9,22) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_23_ : Q.admits grid (8,9,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_9_24_ : Q.admits grid (8,9,24) (⟨1037,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_10_ : Q.admits grid (8,10,10) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_11_ : Q.admits grid (8,10,11) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_12_ : Q.admits grid (8,10,12) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_13_ : Q.admits grid (8,10,13) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_14_ : Q.admits grid (8,10,14) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_15_ : Q.admits grid (8,10,15) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_16_ : Q.admits grid (8,10,16) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_17_ : Q.admits grid (8,10,17) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_18_ : Q.admits grid (8,10,18) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_19_ : Q.admits grid (8,10,19) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_20_ : Q.admits grid (8,10,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_21_ : Q.admits grid (8,10,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_22_ : Q.admits grid (8,10,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_23_ : Q.admits grid (8,10,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_10_24_ : Q.admits grid (8,10,24) (⟨1037,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_11_ : Q.admits grid (8,11,11) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_12_ : Q.admits grid (8,11,12) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_13_ : Q.admits grid (8,11,13) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_14_ : Q.admits grid (8,11,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_15_ : Q.admits grid (8,11,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_16_ : Q.admits grid (8,11,16) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_17_ : Q.admits grid (8,11,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_18_ : Q.admits grid (8,11,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_19_ : Q.admits grid (8,11,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_20_ : Q.admits grid (8,11,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_21_ : Q.admits grid (8,11,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_22_ : Q.admits grid (8,11,22) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_23_ : Q.admits grid (8,11,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_11_24_ : Q.admits grid (8,11,24) (⟨1040,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_12_12_ : Q.admits grid (8,12,12) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_12_13_ : Q.admits grid (8,12,13) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_12_14_ : Q.admits grid (8,12,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_12_15_ : Q.admits grid (8,12,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_12_16_ : Q.admits grid (8,12,16) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_12_17_ : Q.admits grid (8,12,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_12_18_ : Q.admits grid (8,12,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
