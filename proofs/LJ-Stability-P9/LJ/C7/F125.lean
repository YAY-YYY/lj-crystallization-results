import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z13_13_16_ : Q.admits grid (13,13,16) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_13_17_ : Q.admits grid (13,13,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_13_18_ : Q.admits grid (13,13,18) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_13_19_ : Q.admits grid (13,13,19) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_13_20_ : Q.admits grid (13,13,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_13_21_ : Q.admits grid (13,13,21) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_13_22_l : Q.admits grid (13,13,22) (⟨845,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_13_22_r : Q.admits grid (13,13,22) (⟨847,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_13_23_ : Q.admits grid (13,13,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_13_24_l : Q.admits grid (13,13,24) (⟨1065,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_13_24_rll : Q.admits grid (13,13,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_13_24_rlr : Q.admits grid (13,13,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_13_24_rr : Q.admits grid (13,13,24) (⟨1100,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_14_14_ : Q.admits grid (13,14,14) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_15_ : Q.admits grid (13,14,15) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_16_ : Q.admits grid (13,14,16) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_17_ : Q.admits grid (13,14,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_18_ : Q.admits grid (13,14,18) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_19_ : Q.admits grid (13,14,19) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_20_ : Q.admits grid (13,14,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_21_ : Q.admits grid (13,14,21) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_22_ : Q.admits grid (13,14,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_23_ : Q.admits grid (13,14,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_14_24_l : Q.admits grid (13,14,24) (⟨1066,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_14_24_rll : Q.admits grid (13,14,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_14_24_rlr : Q.admits grid (13,14,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_14_24_rr : Q.admits grid (13,14,24) (⟨1100,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_15_15_ : Q.admits grid (13,15,15) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_15_16_ : Q.admits grid (13,15,16) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_15_17_ : Q.admits grid (13,15,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_15_18_ : Q.admits grid (13,15,18) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_15_19_ : Q.admits grid (13,15,19) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_15_20_ : Q.admits grid (13,15,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_15_21_ : Q.admits grid (13,15,21) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_15_22_ : Q.admits grid (13,15,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_15_23_ : Q.admits grid (13,15,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_15_24_l : Q.admits grid (13,15,24) (⟨1067,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_15_24_rll : Q.admits grid (13,15,24) (⟨1116,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_15_24_rlr : Q.admits grid (13,15,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_15_24_rr : Q.admits grid (13,15,24) (⟨1101,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_16_16_ : Q.admits grid (13,16,16) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_16_17_ : Q.admits grid (13,16,17) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_16_18_ : Q.admits grid (13,16,18) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_16_19_ : Q.admits grid (13,16,19) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_16_20_ : Q.admits grid (13,16,20) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_16_21_ : Q.admits grid (13,16,21) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_16_22_ : Q.admits grid (13,16,22) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_16_23_ : Q.admits grid (13,16,23) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_16_24_l : Q.admits grid (13,16,24) (⟨1069,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_16_24_rll : Q.admits grid (13,16,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_16_24_rlrl : Q.admits grid (13,16,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_16_24_rlrr : Q.admits grid (13,16,24) (⟨1143,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_16_24_rr : Q.admits grid (13,16,24) (⟨1104,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z13_17_17_lb : Bill := [⟨⟨0,0,197723233858,197723233858,0,0,197723233858,197723233858⟩,⟨2629309139555,1095989831390,2909449348996,1409755958482,2373575215873,881247652259,2655982754650,1194244174077⟩⟩]
theorem z13_17_17_l : Q.admits grid (13,17,17) (⟨840,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 z13_17_17_lb = true := by decide +kernel
def z13_17_17_rlb : Bill := [⟨⟨197723233858,197723233858,0,0,197723233858,197723233858,0,0⟩,⟨3159853123040,2252930098968,3506914439591,2619544189152,2836830673877,1953293993231,3187344016444,2321591247025⟩⟩,⟨⟨0,197723233858,0,197723233858,0,197723233858,0,197723233858⟩,⟨1892801971940,2189111917706,1095989831390,1409755958482,1657447224680,1954497200809,881247652259,1194244174077⟩⟩]
theorem z13_17_17_rl : Q.admits grid (13,17,17) (⟨868,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.left) 0 1 z13_17_17_rlb = true := by decide +kernel
def z13_17_17_rrb : Bill := [⟨⟨197723233858,197723233858,0,0,197723233858,197723233858,0,0⟩,⟨2191346775713,1409772144806,2482346866478,1717683160871,1956027564218,1193607638448,2248388140891,1501469471553⟩⟩,⟨⟨197723233858,0,197723233858,0,197723233858,0,197723233858,0⟩,⟨2254640144964,2619613913436,1278783154093,1664594040839,1956418309687,2323068426749,1004163153096,1389913438120⟩⟩]
theorem z13_17_17_rr : Q.admits grid (13,17,17) (⟨869,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.right) 0 1 z13_17_17_rrb = true := by decide +kernel
def z13_17_18_lb : Bill := [⟨⟨0,0,197723233858,197723233858,0,0,197723233858,197723233858⟩,⟨1095989831390,-1195976634940,1409755958482,-831669468813,881247652259,-1356894747280,1194244174077,-997176474559⟩⟩]
theorem z13_17_18_l : Q.admits grid (13,17,18) (⟨841,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 z13_17_18_lb = true := by decide +kernel
def z13_17_18_rb : Bill := [⟨⟨197723233858,197723233858,0,0,197723233858,197723233858,0,0⟩,⟨1409772144806,-837999766704,1717683160871,-481729627894,1193607638448,-1004023971767,1501469471553,-651353720934⟩⟩]
theorem z13_17_18_r : Q.admits grid (13,17,18) (⟨841,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 z13_17_18_rb = true := by decide +kernel
theorem z13_17_19_ : Q.admits grid (13,17,19) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_17_20_ : Q.admits grid (13,17,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_17_21_ : Q.admits grid (13,17,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_17_22_l : Q.admits grid (13,17,22) (⟨848,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_22_rl : Q.admits grid (13,17,22) (⟨876,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_22_rr : Q.admits grid (13,17,22) (⟨876,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_17_23_l : Q.admits grid (13,17,23) (⟨851,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_23_rl : Q.admits grid (13,17,23) (⟨879,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_23_rr : Q.admits grid (13,17,23) (⟨879,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
