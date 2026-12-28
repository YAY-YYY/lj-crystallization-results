import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
def z6_19_21_llb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2808050663853,3215760142398,1574332547546,2402068635436,2795664294409,3211722668658,1558355622067,2390767346749⟩⟩]
theorem z6_19_21_ll : Q.admits grid (6,19,21) (⟨874,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z6_19_21_llb = true := by decide +kernel
theorem z6_19_21_lr : Q.admits grid (6,19,21) (⟨873,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_19_21_r : Q.admits grid (6,19,21) (⟨845,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z6_19_22_llb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨3278975487454,2810054855285,2398106523630,2768492501468,3274672372119,2831428997076,2386013976842,2774403067388⟩⟩]
theorem z6_19_22_ll : Q.admits grid (6,19,22) (⟨876,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z6_19_22_llb = true := by decide +kernel
theorem z6_19_22_lr : Q.admits grid (6,19,22) (⟨876,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_19_22_r : Q.admits grid (6,19,22) (⟨848,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z6_19_23_llb : Bill := [⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2810054855285,403343291532,2768492501468,1380775682356,2831428997076,469185597884,2774403067388,1420853301409⟩⟩]
theorem z6_19_23_ll : Q.admits grid (6,19,23) (⟨879,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z6_19_23_llb = true := by decide +kernel
theorem z6_19_23_lr : Q.admits grid (6,19,23) (⟨879,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_19_23_r : Q.admits grid (6,19,23) (⟨851,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
