import LJ.Radial

/-! Positive spherical kernels for finite configurations. -/
noncomputable section
namespace LJ
open MeasureTheory Finset Set
open scoped RealInnerProductSpace

def sinc (x : ℝ) := if x = 0 then (1:ℝ) else Real.sin x / x

@[simp] theorem sinc_zero : sinc 0 = 1 := by simp [sinc]

/-- Only all-one coefficients are needed in the energy argument. -/
def NonnegSum (f : ℝ → ℝ) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p : ι → E),
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, f ‖p i - p j‖

namespace Angular

theorem sinusoid {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-f t) t) (f0 : f 0 = 0) (x : ℝ) :
    f x = g 0 * Real.sin x := by
  let err t := (f t - g 0 * Real.sin t)^2 + (g t - g 0 * Real.cos t)^2
  have he (t : ℝ) : HasDerivAt err 0 t := by
    have d := (((hf t).sub ((Real.hasDerivAt_sin t).const_mul (g 0))).pow 2).add
      (((hg t).sub ((Real.hasDerivAt_cos t).const_mul (g 0))).pow 2)
    convert d using 1
    norm_num
    ring
  have h := is_const_of_deriv_eq_zero (f := err) (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) x 0
  have e : err 0 = 0 := by simp [err, f0]
  have z : (f x - g 0 * Real.sin x)^2 = 0 := by
    rw [e] at h
    unfold err at h
    nlinarith [sq_nonneg (g x - g 0 * Real.cos x), sq_nonneg (f x - g 0 * Real.sin x)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)

theorem av_zero : av 0 = area := by simp [av, area, integral_const]

theorem av_formula (t : ℝ) : av t = area * sinc t := by
  let f (s : ℝ) := s * av s
  let g (s : ℝ) := av s + s * avD s
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    simpa [g] using (hasDerivAt_id' s).mul (av_diff s)
  have hg (s : ℝ) : HasDerivAt g (-f s) s := by
    convert (av_diff s).add ((hasDerivAt_id' s).mul (avD_diff s)) using 1
    unfold f
    linarith [radial_ode s]
  have h := sinusoid hf hg (by simp [f]) t
  have eg : g 0 = area := by simp [g,av_zero]
  rw [eg] at h
  by_cases e : t = 0
  · simp [e, av_zero]
  rw [sinc, if_neg e, ← mul_div_assoc, eq_div_iff e, mul_comm]
  exact h

theorem wave_formula (k : ℝ) (x : E) : wave (k • x) = area * sinc (k * ‖x‖) := by
  have h : ‖k • x‖ = ‖(k * ‖x‖) • axis 0‖ := by simp [norm_smul,axis]
  rw [radial h, ← av_formula]
  simp only [wave,av,real_inner_smul_left,inner_axis]

theorem cos_sum {ι : Type} (s : Finset ι) (t : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, Real.cos (t i - t j) := by
  simp only [Real.cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end Angular

theorem integral_double {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → ι → α → ℝ)
    (hf : ∀ i j, Integrable (f i j) μ) :
    (∑ i ∈ s, ∑ j ∈ s, ∫ u, f i j u ∂μ) =
    ∫ u, ∑ i ∈ s, ∑ j ∈ s, f i j u ∂μ := by
  rw [integral_finset_sum s (f := fun i u => ∑ j ∈ s, f i j u)
    (fun i _ => integrable_finset_sum s (fun j _ => hf i j))]
  exact sum_congr rfl (fun i _ => (integral_finset_sum s (fun j _ => hf i j)).symm)

open Angular in
theorem sinc_nonnegSum (k : ℝ) : NonnegSum (fun r => sinc (k*r)) := by
  intro ι s p
  apply nonneg_of_mul_nonneg_right _ area_pos
  simp only [mul_sum, ← wave_formula, wave]
  rw [integral_double (μ := σ) s (fun i j u => Real.cos ⟪k • (p i-p j),u.val⟫)]
  · apply integral_nonneg
    intro u
    simpa only [real_inner_smul_left, inner_sub_left, mul_sub] using
      cos_sum s (fun i => k * ⟪p i,u.val⟫)
  · intro i j
    exact integ (by fun_prop)

end LJ
end
