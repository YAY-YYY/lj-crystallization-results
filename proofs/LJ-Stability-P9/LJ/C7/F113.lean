import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z9_13_18_ : Q.admits grid (9,13,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_19_ : Q.admits grid (9,13,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_20_ : Q.admits grid (9,13,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_21_ : Q.admits grid (9,13,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_22_ : Q.admits grid (9,13,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_23_ : Q.admits grid (9,13,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_24_ : Q.admits grid (9,13,24) (⟨1043,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_14_ : Q.admits grid (9,14,14) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_15_ : Q.admits grid (9,14,15) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_16_ : Q.admits grid (9,14,16) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_17_ : Q.admits grid (9,14,17) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_18_ : Q.admits grid (9,14,18) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_19_ : Q.admits grid (9,14,19) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_20_ : Q.admits grid (9,14,20) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_21_ : Q.admits grid (9,14,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_22_ : Q.admits grid (9,14,22) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_23_ : Q.admits grid (9,14,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_14_24_ : Q.admits grid (9,14,24) (⟨1044,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_15_ : Q.admits grid (9,15,15) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_16_ : Q.admits grid (9,15,16) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_17_ : Q.admits grid (9,15,17) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_18_ : Q.admits grid (9,15,18) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_19_ : Q.admits grid (9,15,19) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_20_ : Q.admits grid (9,15,20) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_21_ : Q.admits grid (9,15,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_22_ : Q.admits grid (9,15,22) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_23_ : Q.admits grid (9,15,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_15_24_l : Q.admits grid (9,15,24) (⟨1060,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_15_24_r : Q.admits grid (9,15,24) (⟨1071,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z9_16_16_ : Q.admits grid (9,16,16) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_16_17_ : Q.admits grid (9,16,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_16_18_ : Q.admits grid (9,16,18) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_16_19_ : Q.admits grid (9,16,19) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_16_20_ : Q.admits grid (9,16,20) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_16_21_ : Q.admits grid (9,16,21) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_16_22_ : Q.admits grid (9,16,22) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_16_23_ : Q.admits grid (9,16,23) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_16_24_l : Q.admits grid (9,16,24) (⟨1063,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_16_24_r : Q.admits grid (9,16,24) (⟨1074,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z9_17_17_ : Q.admits grid (9,17,17) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_17_18_ : Q.admits grid (9,17,18) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_17_19_ : Q.admits grid (9,17,19) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_17_20_ : Q.admits grid (9,17,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_17_21_ : Q.admits grid (9,17,21) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_17_22_ : Q.admits grid (9,17,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_17_23_ : Q.admits grid (9,17,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_17_24_l : Q.admits grid (9,17,24) (⟨1065,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_17_24_r : Q.admits grid (9,17,24) (⟨1076,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z9_18_18_ : Q.admits grid (9,18,18) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_18_19_ : Q.admits grid (9,18,19) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_18_20_ : Q.admits grid (9,18,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_18_21_ : Q.admits grid (9,18,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_18_22_ : Q.admits grid (9,18,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_18_23_ : Q.admits grid (9,18,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_18_24_l : Q.admits grid (9,18,24) (⟨1067,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_18_24_r : Q.admits grid (9,18,24) (⟨1078,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z9_19_19_ : Q.admits grid (9,19,19) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_19_20_ : Q.admits grid (9,19,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_19_21_ : Q.admits grid (9,19,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_19_22_ : Q.admits grid (9,19,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_19_23_ : Q.admits grid (9,19,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_19_24_l : Q.admits grid (9,19,24) (⟨1068,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_19_24_r : Q.admits grid (9,19,24) (⟨1080,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z9_20_20_ : Q.admits grid (9,20,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_20_21_ : Q.admits grid (9,20,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_20_22_ : Q.admits grid (9,20,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_20_23_ : Q.admits grid (9,20,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_20_24_l : Q.admits grid (9,20,24) (⟨1069,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_20_24_r : Q.admits grid (9,20,24) (⟨1080,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z9_21_21_ : Q.admits grid (9,21,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_21_22_ : Q.admits grid (9,21,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_21_23_ : Q.admits grid (9,21,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_21_24_l : Q.admits grid (9,21,24) (⟨1071,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_21_24_r : Q.admits grid (9,21,24) (⟨1082,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z9_22_22_ : Q.admits grid (9,22,22) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_22_23_ : Q.admits grid (9,22,23) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
