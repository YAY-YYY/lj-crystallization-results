import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z8_20_23_ : Q.admits grid (8,20,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_20_24_l : Q.admits grid (8,20,24) (⟨1067,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z8_20_24_r : Q.admits grid (8,20,24) (⟨1078,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z8_21_21_ : Q.admits grid (8,21,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_21_22_ : Q.admits grid (8,21,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_21_23_ : Q.admits grid (8,21,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_21_24_l : Q.admits grid (8,21,24) (⟨1069,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z8_21_24_r : Q.admits grid (8,21,24) (⟨1080,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z8_22_22_ : Q.admits grid (8,22,22) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_22_23_ : Q.admits grid (8,22,23) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_22_24_l : Q.admits grid (8,22,24) (⟨1072,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z8_22_24_r : Q.admits grid (8,22,24) (⟨1084,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z8_23_23_ : Q.admits grid (8,23,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z8_23_24_l : Q.admits grid (8,23,24) (⟨1075,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z8_23_24_r : Q.admits grid (8,23,24) (⟨1087,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z9_9_9_ : Q.admits grid (9,9,9) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_10_ : Q.admits grid (9,9,10) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_11_ : Q.admits grid (9,9,11) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_12_ : Q.admits grid (9,9,12) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_13_ : Q.admits grid (9,9,13) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_14_ : Q.admits grid (9,9,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_15_ : Q.admits grid (9,9,15) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_16_ : Q.admits grid (9,9,16) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_17_ : Q.admits grid (9,9,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_18_ : Q.admits grid (9,9,18) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_19_ : Q.admits grid (9,9,19) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_20_ : Q.admits grid (9,9,20) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_21_ : Q.admits grid (9,9,21) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_22_ : Q.admits grid (9,9,22) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_23_ : Q.admits grid (9,9,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_9_24_ : Q.admits grid (9,9,24) (⟨1039,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_10_ : Q.admits grid (9,10,10) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_11_ : Q.admits grid (9,10,11) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_12_ : Q.admits grid (9,10,12) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_13_ : Q.admits grid (9,10,13) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_14_ : Q.admits grid (9,10,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_15_ : Q.admits grid (9,10,15) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_16_ : Q.admits grid (9,10,16) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_17_ : Q.admits grid (9,10,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_18_ : Q.admits grid (9,10,18) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_19_ : Q.admits grid (9,10,19) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_20_ : Q.admits grid (9,10,20) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_21_ : Q.admits grid (9,10,21) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_22_ : Q.admits grid (9,10,22) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_23_ : Q.admits grid (9,10,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_10_24_ : Q.admits grid (9,10,24) (⟨1040,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_11_ : Q.admits grid (9,11,11) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_12_ : Q.admits grid (9,11,12) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_13_ : Q.admits grid (9,11,13) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_14_ : Q.admits grid (9,11,14) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_15_ : Q.admits grid (9,11,15) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_16_ : Q.admits grid (9,11,16) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_17_ : Q.admits grid (9,11,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_18_ : Q.admits grid (9,11,18) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_19_ : Q.admits grid (9,11,19) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_20_ : Q.admits grid (9,11,20) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_21_ : Q.admits grid (9,11,21) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_22_ : Q.admits grid (9,11,22) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_23_ : Q.admits grid (9,11,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_11_24_ : Q.admits grid (9,11,24) (⟨1042,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_12_ : Q.admits grid (9,12,12) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_13_ : Q.admits grid (9,12,13) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_14_ : Q.admits grid (9,12,14) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_15_ : Q.admits grid (9,12,15) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_16_ : Q.admits grid (9,12,16) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_17_ : Q.admits grid (9,12,17) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_18_ : Q.admits grid (9,12,18) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_19_ : Q.admits grid (9,12,19) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_20_ : Q.admits grid (9,12,20) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_21_ : Q.admits grid (9,12,21) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_22_ : Q.admits grid (9,12,22) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_23_ : Q.admits grid (9,12,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_12_24_ : Q.admits grid (9,12,24) (⟨1043,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_13_ : Q.admits grid (9,13,13) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_14_ : Q.admits grid (9,13,14) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_15_ : Q.admits grid (9,13,15) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_16_ : Q.admits grid (9,13,16) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_13_17_ : Q.admits grid (9,13,17) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
