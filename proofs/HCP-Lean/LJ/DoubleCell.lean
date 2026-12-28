import LJ.Translate

/-! A Bravais lattice has an exact two-site presentation using an index-two sublattice. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 2400000


def doubleFirst : Coords ≃ₗ[ℝ] Coords where
  toFun v := ![2*v 0,v 1,v 2]
  invFun v := ![v 0/2,v 1,v 2]
  left_inv x := by ext i;fin_cases i <;> simp
  right_inv x := by ext i;fin_cases i <;> simp;ring
  map_add' x y := by ext i;fin_cases i <;> simp;ring
  map_smul' x y := by ext i;fin_cases i <;> simp;ring

def doubled (B : Coords ≃L[ℝ] E) : Cell where
  B := doubleFirst.toContinuousLinearEquiv.trans B
  d := B (z (1,0,0))
  disjoint n h := by
    have e : doubleFirst (z n) = z (1,0,0) := B.injective h
    have t : (2:ℝ)*n.1=1 := by simpa [doubleFirst,z] using congrFun e 0
    have : 2*n.1=1 := by exact_mod_cast t
    omega

theorem doubled_point (B : Coords ≃L[ℝ] E) (e : Bool) (i j k : ℤ) :
    (doubled B).pt (e,i,j,k) = B (z (2*i+e.toNat,j,k)) := by
  cases e
  · rw [Cell.pt_false]
    change B (doubleFirst _) = _
    apply congrArg B
    ext a;fin_cases a <;> simp [doubleFirst,z]
  rw [Cell.pt_true]
  change B (doubleFirst _) + B _ = _
  rw [← map_add]
  apply congrArg B
  ext a;fin_cases a <;> simp [doubleFirst,z]

theorem doubled_set (B : Coords ≃L[ℝ] E) {L : Submodule ℤ E}
    (h : Generates B L) (u : E) :
    (IsometryEquiv.addLeft u) '' (doubled B).points = coset L u := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨e,i,j,k⟩,rfl⟩,rfl⟩
    change u+(doubled B).pt (e,i,j,k)-u ∈ L
    rw [add_sub_cancel_left,h,doubled_point]
    exact ⟨_,rfl⟩
  intro hx
  obtain ⟨⟨i,j,k⟩,t⟩ := (h (x-u)).mp hx
  let b := decide (i%2=1)
  refine ⟨_,⟨(b,i/2,j,k),rfl⟩,?_⟩
  have d : 2*(i/2)+(b.toNat:ℤ) = i := by
    by_cases e : i%2=1 <;> simp [b,e] <;> omega
  change u+(doubled B).pt _ = _
  rw [doubled_point,d,t]
  abel

theorem IsBravais.two_site {X : Set E} (h : IsBravais X) : IsTwoSite X := by
  obtain ⟨L,u,a,rfl⟩ := h
  obtain ⟨B,g⟩ := a.generates
  obtain ⟨L',p,t⟩ := lattice_of_frame (doubled B).B
  refine ⟨L',u,u+(doubled B).d,p,?_,?_⟩
  · rw [add_sub_cancel_left,t]
    rintro ⟨n,e⟩
    exact (doubled B).disjoint n e
  exact (doubled_set B g u).symm.trans (translate_points (doubled B) t u)

end LJ
end
