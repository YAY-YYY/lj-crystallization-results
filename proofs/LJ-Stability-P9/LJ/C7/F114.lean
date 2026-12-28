import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z9_22_24_l : Q.admits grid (9,22,24) (⟨1074,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_22_24_rl : Q.admits grid (9,22,24) (⟨1104,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_22_24_rrl : Q.admits grid (9,22,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_22_24_rrr : Q.admits grid (9,22,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z9_23_23_ : Q.admits grid (9,23,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z9_23_24_l : Q.admits grid (9,23,24) (⟨1077,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_23_24_rl : Q.admits grid (9,23,24) (⟨1107,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_23_24_rrl : Q.admits grid (9,23,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z9_23_24_rrr : Q.admits grid (9,23,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_10_10_ : Q.admits grid (10,10,10) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_11_ : Q.admits grid (10,10,11) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_12_ : Q.admits grid (10,10,12) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_13_ : Q.admits grid (10,10,13) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_14_ : Q.admits grid (10,10,14) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_15_ : Q.admits grid (10,10,15) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_16_ : Q.admits grid (10,10,16) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_17_ : Q.admits grid (10,10,17) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_18_ : Q.admits grid (10,10,18) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_19_ : Q.admits grid (10,10,19) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_20_ : Q.admits grid (10,10,20) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_21_ : Q.admits grid (10,10,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_22_ : Q.admits grid (10,10,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_23_ : Q.admits grid (10,10,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_10_24_l : Q.admits grid (10,10,24) (⟨1058,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_10_24_r : Q.admits grid (10,10,24) (⟨1069,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_11_11_ : Q.admits grid (10,11,11) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_12_ : Q.admits grid (10,11,12) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_13_ : Q.admits grid (10,11,13) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_14_ : Q.admits grid (10,11,14) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_15_ : Q.admits grid (10,11,15) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_16_ : Q.admits grid (10,11,16) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_17_ : Q.admits grid (10,11,17) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_18_ : Q.admits grid (10,11,18) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_19_ : Q.admits grid (10,11,19) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_20_ : Q.admits grid (10,11,20) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_21_ : Q.admits grid (10,11,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_22_ : Q.admits grid (10,11,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_23_ : Q.admits grid (10,11,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_11_24_l : Q.admits grid (10,11,24) (⟨1059,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_11_24_r : Q.admits grid (10,11,24) (⟨1071,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_12_12_ : Q.admits grid (10,12,12) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_13_ : Q.admits grid (10,12,13) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_14_ : Q.admits grid (10,12,14) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_15_ : Q.admits grid (10,12,15) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_16_ : Q.admits grid (10,12,16) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_17_ : Q.admits grid (10,12,17) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_18_ : Q.admits grid (10,12,18) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_19_ : Q.admits grid (10,12,19) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_20_ : Q.admits grid (10,12,20) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_21_ : Q.admits grid (10,12,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_22_ : Q.admits grid (10,12,22) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_23_ : Q.admits grid (10,12,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_12_24_l : Q.admits grid (10,12,24) (⟨1061,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_12_24_rll : Q.admits grid (10,12,24) (⟨1110,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_12_24_rlr : Q.admits grid (10,12,24) (⟨1112,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_12_24_rr : Q.admits grid (10,12,24) (⟨1095,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_13_13_ : Q.admits grid (10,13,13) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_14_ : Q.admits grid (10,13,14) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_15_ : Q.admits grid (10,13,15) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_16_ : Q.admits grid (10,13,16) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_17_ : Q.admits grid (10,13,17) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_18_ : Q.admits grid (10,13,18) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_19_ : Q.admits grid (10,13,19) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_20_ : Q.admits grid (10,13,20) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_21_ : Q.admits grid (10,13,21) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_22_ : Q.admits grid (10,13,22) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_23_ : Q.admits grid (10,13,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_13_24_l : Q.admits grid (10,13,24) (⟨1060,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_13_24_rll : Q.admits grid (10,13,24) (⟨1109,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_13_24_rlr : Q.admits grid (10,13,24) (⟨1112,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_13_24_rr : Q.admits grid (10,13,24) (⟨1094,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_14_14_ : Q.admits grid (10,14,14) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_14_15_ : Q.admits grid (10,14,15) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_14_16_ : Q.admits grid (10,14,16) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_14_17_ : Q.admits grid (10,14,17) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_14_18_ : Q.admits grid (10,14,18) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_14_19_ : Q.admits grid (10,14,19) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_14_20_ : Q.admits grid (10,14,20) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
