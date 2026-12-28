import LJ.PointEnergy

/-! Full lattices defined by three independent vectors and their integer span. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 2400000


/-- A full rank lattice, with no metric, reduction or covolume constraint. -/
def FullLattice (L : Submodule ℤ E) : Prop :=
  ∃ v : Fin 3 → E, LinearIndependent ℝ v ∧ L = Submodule.span ℤ (range v)

def coset (L : Submodule ℤ E) (u : E) : Set E := {x | x-u ∈ L}

/-- A motif of two identical atoms, at arbitrary locations in a period cell. -/
def IsTwoSite (X : Set E) : Prop :=
  ∃ (L : Submodule ℤ E) (u v : E), FullLattice L ∧ v-u ∉ L ∧ X = coset L u ∪ coset L v

def IsBravais (X : Set E) : Prop :=
  ∃ (L : Submodule ℤ E) (u : E), FullLattice L ∧ X = coset L u

def Generates (B : Coords ≃L[ℝ] E) (L : Submodule ℤ E) : Prop :=
  ∀ x : E, x ∈ L ↔ ∃ n : Z3, B (z n) = x

theorem generated {B : Coords ≃L[ℝ] E} {v : Fin 3 → E}
    (e : ∀ x, B x = ∑ i, x i • v i) : Generates B (Submodule.span ℤ (range v)) := by
  intro x
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨(t 0,t 1,t 2),?_⟩
    simp [e,Fin.sum_univ_three,z,Int.cast_smul_eq_zsmul]
  rintro ⟨⟨i,j,k⟩,rfl⟩
  exact ⟨![i,j,k],by simp [e,Fin.sum_univ_three,z,Int.cast_smul_eq_zsmul]⟩

theorem FullLattice.generates {L : Submodule ℤ E} (h : FullLattice L) :
    ∃ B : Coords ≃L[ℝ] E, Generates B L := by
  obtain ⟨v,l,rfl⟩ := h
  let b := basisOfLinearIndependentOfCardEqFinrank l (finrank_euclideanSpace).symm
  refine ⟨b.equivFun.symm.toContinuousLinearEquiv,generated ?_⟩
  intro x
  change b.equivFun.symm x = _
  rw [Basis.equivFun_symm_apply]
  have e : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  rw [e]

theorem lattice_of_frame (B : Coords ≃L[ℝ] E) :
    ∃ L : Submodule ℤ E, FullLattice L ∧ Generates B L := by
  let b := (Pi.basisFun ℝ (Fin 3)).map B.toLinearEquiv
  refine ⟨_,⟨b,b.linearIndependent,rfl⟩,generated ?_⟩
  intro x
  have a := (Pi.basisFun ℝ (Fin 3)).sum_equivFun x
  rw [Pi.basisFun_equivFun] at a
  have g := congrArg B a.symm
  rw [map_sum] at g
  simp only [map_smul,LinearEquiv.refl_apply] at g
  exact g

end LJ
end
