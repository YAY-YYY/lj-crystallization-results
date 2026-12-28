import LJ.Gram
import LJ.Loss

/-! Bounding the relative displacement without imposing any relation between the two free layers. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open scoped RealInnerProductSpace
namespace Chart

variable {m : Kind} {X L : ℝ} {B : Chart}

theorem vertical (B : Chart) (t : ‖flat B.T‖^2 ≤ 1/240) :
    ‖B.W‖^2 ≤ 32/25*‖flat B.W‖^2+9*⟪B.T,B.W⟫^2 := by
  let d : ℝ := B.T 0*B.W 0+B.T 1*B.W 1
  have f : d^2 ≤ ‖flat B.T‖^2*‖flat B.W‖^2 := by
    simp [flat,xyz_sq,d]
    linarith only [sq_nonneg (B.T 0*B.W 1-B.T 1*B.W 0)]
  have u := f.trans (mul_le_mul_of_nonneg_right t (sq_nonneg _))
  have e : B.T 2*B.W 2 = ⟪B.T,B.W⟫-d := by rw [xyz_inner];unfold d;ring
  have p : (B.T 2*B.W 2)^2 ≤ 5/4*⟪B.T,B.W⟫^2+5*d^2 := by
    rw [e]
    exact (show ∀ r d : ℝ, (r-d)^2 ≤ 5/4*r^2+5*d^2 from fun r d => by
      linarith only [sq_nonneg (r+4*d)]) _ _
  have g := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) B.t₂.le 2) (sq_nonneg (B.W 2))
  have h : ‖B.W‖^2 = ‖flat B.W‖^2 + B.W 2^2 := by simp [xyz_sq,flat]
  linarith only [h,p,u,g,sq_nonneg ‖flat B.W‖,sq_nonneg ⟪B.T,B.W⟫]

theorem controlled (r : Range m X L) (a : Small m (B.strain m X L)) :
    Controlled m (B.strain m X L) := by
  have d : ‖flat B.T‖^2 ≤ 1/240 := by
    apply le_trans (dual_bound r a B.T)
    change 5/4*aSq m (B.strain m X L) ≤ _
    linarith only [(control a).2.2.1]
  refine ⟨a,sq_nonneg _,?_⟩
  have f : ‖flat B.W‖^2 ≤ 5/4*pSq m (B.strain m X L) := dual_bound r a B.W
  change ‖B.W‖^2 ≤ _ + 9*⟪B.T,B.W⟫^2
  linarith only [f,B.vertical d]

end Chart

end LJ.Rigid
end
