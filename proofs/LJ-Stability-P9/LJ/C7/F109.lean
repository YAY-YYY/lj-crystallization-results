import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z7_13_21_ : Q.admits grid (7,13,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_13_22_ : Q.admits grid (7,13,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_13_23_ : Q.admits grid (7,13,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_13_24_l : Q.admits grid (7,13,24) (⟨1054,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_13_24_r : Q.admits grid (7,13,24) (⟨1065,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_14_14_ : Q.admits grid (7,14,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_15_ : Q.admits grid (7,14,15) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_16_ : Q.admits grid (7,14,16) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_17_ : Q.admits grid (7,14,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_18_ : Q.admits grid (7,14,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_19_ : Q.admits grid (7,14,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_20_ : Q.admits grid (7,14,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_21_ : Q.admits grid (7,14,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_22_ : Q.admits grid (7,14,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_23_ : Q.admits grid (7,14,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_14_24_l : Q.admits grid (7,14,24) (⟨1055,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_14_24_r : Q.admits grid (7,14,24) (⟨1066,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_15_15_ : Q.admits grid (7,15,15) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_15_16_ : Q.admits grid (7,15,16) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_15_17_ : Q.admits grid (7,15,17) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_15_18_ : Q.admits grid (7,15,18) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_15_19_ : Q.admits grid (7,15,19) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_15_20_ : Q.admits grid (7,15,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_15_21_ : Q.admits grid (7,15,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_15_22_ : Q.admits grid (7,15,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_15_23_ : Q.admits grid (7,15,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_15_24_l : Q.admits grid (7,15,24) (⟨1056,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_15_24_r : Q.admits grid (7,15,24) (⟨1067,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_16_16_ : Q.admits grid (7,16,16) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_16_17_ : Q.admits grid (7,16,17) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_16_18_ : Q.admits grid (7,16,18) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_16_19_ : Q.admits grid (7,16,19) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_16_20_ : Q.admits grid (7,16,20) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_16_21_ : Q.admits grid (7,16,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_16_22_ : Q.admits grid (7,16,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_16_23_ : Q.admits grid (7,16,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_16_24_l : Q.admits grid (7,16,24) (⟨1059,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_16_24_r : Q.admits grid (7,16,24) (⟨1070,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_17_17_ : Q.admits grid (7,17,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_17_18_ : Q.admits grid (7,17,18) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_17_19_ : Q.admits grid (7,17,19) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_17_20_ : Q.admits grid (7,17,20) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_17_21_ : Q.admits grid (7,17,21) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_17_22_ : Q.admits grid (7,17,22) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_17_23_ : Q.admits grid (7,17,23) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_17_24_l : Q.admits grid (7,17,24) (⟨1062,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_17_24_rl : Q.admits grid (7,17,24) (⟨1091,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_17_24_rr : Q.admits grid (7,17,24) (⟨1096,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_18_18_ : Q.admits grid (7,18,18) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_18_19_ : Q.admits grid (7,18,19) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_18_20_ : Q.admits grid (7,18,20) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_18_21_ : Q.admits grid (7,18,21) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_18_22_ : Q.admits grid (7,18,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_18_23_ : Q.admits grid (7,18,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_18_24_l : Q.admits grid (7,18,24) (⟨1064,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_18_24_rl : Q.admits grid (7,18,24) (⟨1093,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_18_24_rr : Q.admits grid (7,18,24) (⟨1098,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_19_19_ : Q.admits grid (7,19,19) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_19_20_ : Q.admits grid (7,19,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_19_21_ : Q.admits grid (7,19,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_19_22_ : Q.admits grid (7,19,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_19_23_ : Q.admits grid (7,19,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_19_24_l : Q.admits grid (7,19,24) (⟨1065,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_19_24_r : Q.admits grid (7,19,24) (⟨1076,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_20_20_ : Q.admits grid (7,20,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_20_21_ : Q.admits grid (7,20,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_20_22_ : Q.admits grid (7,20,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_20_23_ : Q.admits grid (7,20,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_20_24_l : Q.admits grid (7,20,24) (⟨1066,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_20_24_r : Q.admits grid (7,20,24) (⟨1077,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_21_21_ : Q.admits grid (7,21,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_21_22_ : Q.admits grid (7,21,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_21_23_ : Q.admits grid (7,21,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_21_24_l : Q.admits grid (7,21,24) (⟨1067,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_21_24_r : Q.admits grid (7,21,24) (⟨1078,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_22_22_ : Q.admits grid (7,22,22) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_22_23_ : Q.admits grid (7,22,23) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
