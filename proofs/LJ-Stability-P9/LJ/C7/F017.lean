import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z2_8_23_lll : Q.admits grid (2,8,23) (⟨936,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 1 Cell.left) 52970100056684507432632922166154963811609137081187369631700917292178356434587976071182958594205637013987921300665006555701641511371320230116346443370936580841146223974647000432014465332031250000000000000000 81816155951 [] = true := by decide +kernel
theorem z2_8_23_llr : Q.admits grid (2,8,23) (⟨899,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z2_8_23_lrll : Q.admits grid (2,8,23) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.left) 1 0 [] = true := by decide +kernel
theorem z2_8_23_lrlr : Q.admits grid (2,8,23) (⟨928,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z2_8_23_lrr : Q.admits grid (2,8,23) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_8_23_r : Q.admits grid (2,8,23) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_8_24_ : Q.admits grid (2,8,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_9_9_ : Q.admits grid (2,9,9) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_10_ : Q.admits grid (2,9,10) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_11_ : Q.admits grid (2,9,11) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_12_ : Q.admits grid (2,9,12) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_13_ : Q.admits grid (2,9,13) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_14_ : Q.admits grid (2,9,14) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_15_ : Q.admits grid (2,9,15) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_16_ : Q.admits grid (2,9,16) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_17_ : Q.admits grid (2,9,17) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_18_ : Q.admits grid (2,9,18) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_19_ : Q.admits grid (2,9,19) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_20_ : Q.admits grid (2,9,20) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_21_ : Q.admits grid (2,9,21) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_22_ : Q.admits grid (2,9,22) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_23_ : Q.admits grid (2,9,23) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_9_24_ : Q.admits grid (2,9,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_10_10_ : Q.admits grid (2,10,10) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_11_ : Q.admits grid (2,10,11) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_12_ : Q.admits grid (2,10,12) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_13_ : Q.admits grid (2,10,13) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_14_ : Q.admits grid (2,10,14) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_15_ : Q.admits grid (2,10,15) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_16_ : Q.admits grid (2,10,16) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_17_ : Q.admits grid (2,10,17) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_18_ : Q.admits grid (2,10,18) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_19_ : Q.admits grid (2,10,19) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_20_ : Q.admits grid (2,10,20) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_21_ : Q.admits grid (2,10,21) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_22_ : Q.admits grid (2,10,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_23_ : Q.admits grid (2,10,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_10_24_ : Q.admits grid (2,10,24) (⟨1031,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_11_ : Q.admits grid (2,11,11) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_12_ : Q.admits grid (2,11,12) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_13_ : Q.admits grid (2,11,13) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_14_ : Q.admits grid (2,11,14) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_15_ : Q.admits grid (2,11,15) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_16_ : Q.admits grid (2,11,16) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_17_ : Q.admits grid (2,11,17) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_18_ : Q.admits grid (2,11,18) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_19_ : Q.admits grid (2,11,19) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_20_ : Q.admits grid (2,11,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_21_ : Q.admits grid (2,11,21) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_22_ : Q.admits grid (2,11,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_23_ : Q.admits grid (2,11,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_11_24_ : Q.admits grid (2,11,24) (⟨1033,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_12_ : Q.admits grid (2,12,12) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_13_ : Q.admits grid (2,12,13) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_14_ : Q.admits grid (2,12,14) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_15_ : Q.admits grid (2,12,15) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_16_ : Q.admits grid (2,12,16) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_17_ : Q.admits grid (2,12,17) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_18_ : Q.admits grid (2,12,18) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_19_ : Q.admits grid (2,12,19) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_20_ : Q.admits grid (2,12,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_21_ : Q.admits grid (2,12,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_22_ : Q.admits grid (2,12,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_23_ : Q.admits grid (2,12,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_12_24_ : Q.admits grid (2,12,24) (⟨1035,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_13_ : Q.admits grid (2,13,13) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_14_ : Q.admits grid (2,13,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_15_ : Q.admits grid (2,13,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_16_ : Q.admits grid (2,13,16) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_17_ : Q.admits grid (2,13,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_18_ : Q.admits grid (2,13,18) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_19_ : Q.admits grid (2,13,19) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_20_ : Q.admits grid (2,13,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_21_ : Q.admits grid (2,13,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_22_ : Q.admits grid (2,13,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_23_ : Q.admits grid (2,13,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_13_24_ : Q.admits grid (2,13,24) (⟨1036,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_14_14_ : Q.admits grid (2,14,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
