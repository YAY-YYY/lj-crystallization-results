import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z5_19_23_l : Q.admits grid (5,19,23) (⟨851,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z5_19_23_rb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨2749082864094,218487191987,2750635507052,1267850469166,2810054855285,403343291532,2768492501468,1380775682356⟩⟩]
theorem z5_19_23_r : Q.admits grid (5,19,23) (⟨851,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z5_19_23_rb = true := by decide +kernel
end LJ.C7
