import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z1_5_22_lll : Q.admits grid (1,5,22) (⟨894,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z1_5_22_llr : Q.admits grid (1,5,22) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 1 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z1_5_22_lrll : Q.admits grid (1,5,22) (⟨923,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 1 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z1_5_22_lrlr : Q.admits grid (1,5,22) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 1 Cell.right) 1 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z1_5_22_lrrl : Q.admits grid (1,5,22) (⟨923,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 1 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z1_5_22_lrrr : Q.admits grid (1,5,22) (⟨955,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 1 Cell.right) 1 Cell.right) 2 Cell.right) 669917919684772829956430260499206577196707552188103326016373632236917926965990946336470319967996004525322297432315827870001961082083606528000000000000000000000000000000000000000000000000000000000000000000 2038668377 [] = true := by decide +kernel
theorem z1_5_22_r : Q.admits grid (1,5,22) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z1_5_23_ : Q.admits grid (1,5,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_5_24_ : Q.admits grid (1,5,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_6_6_ : Q.admits grid (1,6,6) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_7_ : Q.admits grid (1,6,7) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_8_ : Q.admits grid (1,6,8) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_9_ : Q.admits grid (1,6,9) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_10_ : Q.admits grid (1,6,10) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_11_ : Q.admits grid (1,6,11) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_12_ : Q.admits grid (1,6,12) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_13_ : Q.admits grid (1,6,13) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_14_ : Q.admits grid (1,6,14) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_15_ : Q.admits grid (1,6,15) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_16_ : Q.admits grid (1,6,16) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_17_ : Q.admits grid (1,6,17) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_18_ : Q.admits grid (1,6,18) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_19_ : Q.admits grid (1,6,19) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_20_ : Q.admits grid (1,6,20) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_21_ : Q.admits grid (1,6,21) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_6_22_ll : Q.admits grid (1,6,22) (⟨867,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z1_6_22_lrl : Q.admits grid (1,6,22) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z1_6_22_lrr : Q.admits grid (1,6,22) (⟨896,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z1_6_22_r : Q.admits grid (1,6,22) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z1_6_23_ : Q.admits grid (1,6,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_6_24_ : Q.admits grid (1,6,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_7_7_ : Q.admits grid (1,7,7) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_8_ : Q.admits grid (1,7,8) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_9_ : Q.admits grid (1,7,9) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_10_ : Q.admits grid (1,7,10) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_11_ : Q.admits grid (1,7,11) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_12_ : Q.admits grid (1,7,12) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_13_ : Q.admits grid (1,7,13) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_14_ : Q.admits grid (1,7,14) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_15_ : Q.admits grid (1,7,15) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_16_ : Q.admits grid (1,7,16) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_17_ : Q.admits grid (1,7,17) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_18_ : Q.admits grid (1,7,18) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_19_ : Q.admits grid (1,7,19) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_20_ : Q.admits grid (1,7,20) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_21_ : Q.admits grid (1,7,21) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_7_22_l : Q.admits grid (1,7,22) (⟨839,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z1_7_22_rl : Q.admits grid (1,7,22) (⟨900,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 574730431288632806980988324968012659185464597867304170030948190690132660491699109841098024003353812678022065829025504458088594659509157232640000000000000000000000000000000000000000000000000000000000000000 3718707637 [] = true := by decide +kernel
theorem z1_7_22_rr : Q.admits grid (1,7,22) (⟨58,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z1_7_23_ : Q.admits grid (1,7,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_7_24_ : Q.admits grid (1,7,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_8_8_ : Q.admits grid (1,8,8) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_9_ : Q.admits grid (1,8,9) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_10_ : Q.admits grid (1,8,10) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_11_ : Q.admits grid (1,8,11) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_12_ : Q.admits grid (1,8,12) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_13_ : Q.admits grid (1,8,13) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_14_ : Q.admits grid (1,8,14) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_15_ : Q.admits grid (1,8,15) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_16_ : Q.admits grid (1,8,16) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_17_ : Q.admits grid (1,8,17) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_18_ : Q.admits grid (1,8,18) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_19_ : Q.admits grid (1,8,19) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_20_ : Q.admits grid (1,8,20) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_21_ : Q.admits grid (1,8,21) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_22_ : Q.admits grid (1,8,22) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_23_ : Q.admits grid (1,8,23) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_8_24_ : Q.admits grid (1,8,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_9_9_ : Q.admits grid (1,9,9) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_9_10_ : Q.admits grid (1,9,10) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_9_11_ : Q.admits grid (1,9,11) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_9_12_ : Q.admits grid (1,9,12) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_9_13_ : Q.admits grid (1,9,13) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_9_14_ : Q.admits grid (1,9,14) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_9_15_ : Q.admits grid (1,9,15) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_9_16_ : Q.admits grid (1,9,16) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_9_17_ : Q.admits grid (1,9,17) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_9_18_ : Q.admits grid (1,9,18) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
