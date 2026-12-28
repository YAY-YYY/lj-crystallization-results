import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z1_2_21_ll : Q.admits grid (1,2,21) (⟨58,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z1_2_21_lr : Q.admits grid (1,2,21) (⟨869,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z1_2_21_r : Q.admits grid (1,2,21) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z1_2_22_ : Q.admits grid (1,2,22) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_2_23_ : Q.admits grid (1,2,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_2_24_ : Q.admits grid (1,2,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_3_3_ : Q.admits grid (1,3,3) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_4_ : Q.admits grid (1,3,4) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_5_ : Q.admits grid (1,3,5) (⟨780,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_6_ : Q.admits grid (1,3,6) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_7_ : Q.admits grid (1,3,7) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_8_ : Q.admits grid (1,3,8) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_9_ : Q.admits grid (1,3,9) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_10_ : Q.admits grid (1,3,10) (⟨789,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_11_ : Q.admits grid (1,3,11) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_12_ : Q.admits grid (1,3,12) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_13_ : Q.admits grid (1,3,13) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_14_ : Q.admits grid (1,3,14) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_15_ : Q.admits grid (1,3,15) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_16_ : Q.admits grid (1,3,16) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_17_ : Q.admits grid (1,3,17) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_18_ : Q.admits grid (1,3,18) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_19_ : Q.admits grid (1,3,19) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_20_ : Q.admits grid (1,3,20) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_3_21_l : Q.admits grid (1,3,21) (⟨839,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z1_3_21_rl : Q.admits grid (1,3,21) (⟨58,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z1_3_21_rr : Q.admits grid (1,3,21) (⟨868,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z1_3_22_ : Q.admits grid (1,3,22) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_3_23_ : Q.admits grid (1,3,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_3_24_ : Q.admits grid (1,3,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_4_4_ : Q.admits grid (1,4,4) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_5_ : Q.admits grid (1,4,5) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_6_ : Q.admits grid (1,4,6) (⟨780,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_7_ : Q.admits grid (1,4,7) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_8_ : Q.admits grid (1,4,8) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_9_ : Q.admits grid (1,4,9) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_10_ : Q.admits grid (1,4,10) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_11_ : Q.admits grid (1,4,11) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_12_ : Q.admits grid (1,4,12) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_13_ : Q.admits grid (1,4,13) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_14_ : Q.admits grid (1,4,14) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_15_ : Q.admits grid (1,4,15) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_16_ : Q.admits grid (1,4,16) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_17_ : Q.admits grid (1,4,17) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_18_ : Q.admits grid (1,4,18) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_19_ : Q.admits grid (1,4,19) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_20_ : Q.admits grid (1,4,20) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_4_21_l : Q.admits grid (1,4,21) (⟨837,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z1_4_21_rll : Q.admits grid (1,4,21) (⟨929,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 2 Cell.left) 1028562828543747965751404944038174094568913677930471325956522153243066901966776107798385349755485697126175440884241956175141938483292280988042038197669068800000000000000000000000000000000000000000000000000 44207019203 [] = true := by decide +kernel
theorem z1_4_21_rlr : Q.admits grid (1,4,21) (⟨930,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 2 Cell.right) 4173742202992799822353341113822999515863261406295539448762837152397936327720502196892381991555003715232025221300924606451452700146890731340091719223944937472000000000000000000000000000000000000000000000000 40781249227 [] = true := by decide +kernel
theorem z1_4_21_rr : Q.admits grid (1,4,21) (⟨867,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z1_4_22_lll : Q.admits grid (1,4,22) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z1_4_22_llrl : Q.admits grid (1,4,22) (⟨959,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.right) 2 Cell.left) 1470564190526919450155932456372452986347824000501740961893632574005749821006779212910685758034936929426391566607693683314234745446067077120000000000000000000000000000000000000000000000000000000000000000000 44433232279 [] = true := by decide +kernel
theorem z1_4_22_llrr : Q.admits grid (1,4,22) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z1_4_22_lr : Q.admits grid (1,4,22) (⟨58,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z1_4_22_r : Q.admits grid (1,4,22) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z1_4_23_ : Q.admits grid (1,4,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_4_24_ : Q.admits grid (1,4,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z1_5_5_ : Q.admits grid (1,5,5) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_6_ : Q.admits grid (1,5,6) (⟨780,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_7_ : Q.admits grid (1,5,7) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_8_ : Q.admits grid (1,5,8) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_9_ : Q.admits grid (1,5,9) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_10_ : Q.admits grid (1,5,10) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_11_ : Q.admits grid (1,5,11) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_12_ : Q.admits grid (1,5,12) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_13_ : Q.admits grid (1,5,13) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_14_ : Q.admits grid (1,5,14) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_15_ : Q.admits grid (1,5,15) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_16_ : Q.admits grid (1,5,16) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_17_ : Q.admits grid (1,5,17) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_18_ : Q.admits grid (1,5,18) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_19_ : Q.admits grid (1,5,19) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_20_ : Q.admits grid (1,5,20) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z1_5_21_ : Q.admits grid (1,5,21) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
