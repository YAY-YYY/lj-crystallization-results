import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
def z4_16_21_llb : Bill := [⟨⟨199465146815,199465146815,199465146815,199465146815,98944796366,98944796366,98944796366,98944796366⟩,⟨3079090861286,1974030816022,3480724796207,2737389009002,3123320418365,2063618481458,3503377880522,2797996893013⟩⟩]
theorem z4_16_21_ll : Q.admits grid (4,16,21) (⟨871,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z4_16_21_llb = true := by decide +kernel
def z4_16_21_lrlb : Bill := [⟨⟨98944796366,98944796366,98944796366,98944796366,48684621142,48684621142,48684621142,48684621142⟩,⟨3134644963568,2063953657211,3517925095558,2805185992717,3155986498911,2107634673344,3528654277781,2834622004654⟩⟩]
theorem z4_16_21_lrl : Q.admits grid (4,16,21) (⟨899,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.right) 0 Cell.left) 0 1 z4_16_21_lrlb = true := by decide +kernel
theorem z4_16_21_lrr : Q.admits grid (4,16,21) (⟨899,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_16_21_r : Q.admits grid (4,16,21) (⟨843,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
