import LJ.Chart

/-! A lower bound on the planar Gram form and a bound on its dual, proved by elementary squares. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open scoped RealInnerProductSpace

variable {m : Kind} {v : Dev} {X L : ℝ}

theorem planar_error (a : Small m v) (x y : ℝ) :
    -(8/100)*(x^2+κ m*y^2) ≤ v.f*(x^2-κ m*y^2)+2*κ m*v.g*x*y := by
  have p := κ_pos m
  have q := (control a).2.1
  have h := mul_le_mul_of_nonneg_right q (sq_nonneg (x^2+κ m*y^2))
  have f := mul_nonneg p.le (sq_nonneg (v.g*(x^2-κ m*y^2)-2*x*y*v.f))
  by_contra! t
  have u := pow_lt_pow_left₀
    (show 8/100*(x^2+κ m*y^2) < -(v.f*(x^2-κ m*y^2)+2*κ m*v.g*x*y) by linarith only [t])
    (by positivity) (show 2 ≠ (0:ℕ) by decide)
  unfold hSq at h
  linarith only [h,u,f,sq_nonneg (x^2+κ m*y^2)]

namespace Chart
variable {B : Chart}

theorem planar_lower (r : Range m X L) (a : Small m (B.strain m X L)) (x y : ℝ) :
    4/5*(x^2+κ m*y^2) ≤ ‖x • B.U + y • B.V‖^2 := by
  have p := κ_pos m
  have e := (control a).1
  have l : 4/5+8/100 ≤ X+(B.strain m X L).t := by nlinarith only [e,r.xl]
  have g := mul_le_mul_of_nonneg_right l (show 0 ≤ x^2+κ m*y^2 by positivity)
  rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,
    B.U_sq m X L,B.V_sq m X L,B.UV m X L]
  linarith only [planar_error a x y,g]

def flat (z : E) := xyz (z 0) (z 1) 0

theorem spanning (B : Chart) (z : E) : ∃ x y : ℝ, flat z = x • B.U + y • B.V := by
  let y := z 1 / B.V 1
  refine ⟨(z 0-y*B.V 0)/B.U 0,y,?_⟩
  ext k
  fin_cases k <;> simp [flat,B.u₁,B.u₂,B.v₂,div_mul_cancel₀ _ B.u₀.ne']
  exact (div_mul_cancel₀ _ B.v₁.ne').symm

theorem dual_bound (r : Range m X L) (a : Small m (B.strain m X L)) (z : E) :
    ‖flat z‖^2 ≤ 5/4*(⟪B.U,z⟫^2+κ m*(⟪B.V,z⟫/κ m)^2) := by
  obtain ⟨x,y,h⟩ := B.spanning z
  have g := planar_lower r a x y
  rw [← h] at g
  have e : ‖flat z‖^2 = x*⟪B.U,z⟫+y*⟪B.V,z⟫ := by
    calc
      _ = ⟪flat z,z⟫ := by rw [xyz_sq,xyz_inner];simp [flat];ring
      _ = _ := by rw [h,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have k := κ_pos m
  let u := ⟪B.U,z⟫
  let w := ⟪B.V,z⟫/κ m
  have b : ‖flat z‖^2 = x*u+y*κ m*w := by
    rw [e]
    unfold u w
    rw [mul_assoc y,mul_div_cancel₀ _ k.ne']
  have t : 0 ≤ u^2+κ m*w^2 := by positivity
  change _ ≤ 5/4*(u^2+κ m*w^2)
  rcases (sq_nonneg ‖flat z‖).eq_or_lt with q|q
  · rw [← q]; positivity
  apply le_of_mul_le_mul_left _ q
  have f := mul_le_mul_of_nonneg_right g t
  have d := mul_nonneg k.le (sq_nonneg (x*w-y*u))
  linarith only [f,d,congrArg (fun c : ℝ => c^2) b]

end Chart

end LJ.Rigid
end
