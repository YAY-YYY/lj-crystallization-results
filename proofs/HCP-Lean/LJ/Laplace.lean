import LJ.Sinc
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Laplace moments of plane waves. The only transform used below is proved by integration by parts. -/
noncomputable section
namespace LJ.Laplace
open Complex MeasureTheory Set Filter
open scoped Topology

def den (r : ℝ) : ℂ := 1 - r*I
def term (n : ℕ) (r t : ℝ) := (t:ℂ)^n * Complex.exp (-den r * t)

theorem den_ne (r : ℝ) : den r ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [den] at this

theorem term_norm (n : ℕ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖term n r t‖ = t^n * Real.exp (-t) := by
  simp [term,den,norm_mul, Complex.norm_exp, abs_of_nonneg ht]

theorem term_int (n : ℕ) (r : ℝ) : Integrable (term n r) (volume.restrict (Ioi 0)) := by
  have h : IntegrableOn (fun t : ℝ => t^n * Real.exp (-t)) (Ioi 0) := by
    simpa [Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_rpow (s := (n:ℝ)) (p := 1) (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) le_rfl
  refine Integrable.mono' h (by apply Continuous.aestronglyMeasurable; unfold term; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (term_norm n r (le_of_lt ht)).le

theorem term_limit (n : ℕ) (r : ℝ) : Tendsto (term n r) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (term_norm n r ht).symm

theorem term_deriv (n : ℕ) (r x : ℝ) :
    HasDerivAt (term (n+1) r) (((n:ℂ)+1)*term n r x - den r * term (n+1) r x) x := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by simpa using (hasDerivAt_id' x).ofReal_comp
  unfold term
  have hp := ((hasDerivAt_id' x).pow (n+1)).ofReal_comp
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_natCast] at hp
  convert hp.mul (h.const_mul (-den r)).cexp using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  ring

theorem laplace (n : ℕ) (r : ℝ) :
    (∫ t in Ioi (0:ℝ), term n r t) = (n.factorial:ℂ) / den r ^ (n+1) := by
  induction n with
  | zero =>
    have h : (-den r).re < 0 := by simp [den]
    simpa [term] using integral_exp_mul_complex_Ioi h 0
  | succ n ih =>
    have e := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
      (fun x _ => term_deriv n r x)
      (((term_int n r).const_mul ((n:ℂ)+1)).sub ((term_int (n+1) r).const_mul (den r)))
      (term_limit (n+1) r)
    rw [integral_sub ((term_int n r).const_mul _) ((term_int (n+1) r).const_mul _),
      integral_const_mul, integral_const_mul, ih, show term (n+1) r 0 = 0 by simp [term],
      sub_zero, sub_eq_zero] at e
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ (den r) (n+1), div_mul_eq_div_div, eq_div_iff (den_ne r), mul_comm _ (den r),
      ← e, mul_div_assoc]

theorem term_im (n : ℕ) (r t : ℝ) : (term n r t).im =
    t^n * Real.exp (-t) * Real.sin (r*t) := by
  rw [term, ← Complex.ofReal_pow]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp [Complex.exp_im, den, mul_assoc]

theorem real_moment (n : ℕ) :
    (∫ t in Ioi (0:ℝ), t^n * Real.exp (-t)) = n.factorial := by
  have h := integral_re (term_int n 0)
  rw [laplace] at h
  simpa [term, den, ← Complex.ofReal_pow, Complex.exp_re] using h

def radialTerm (n : ℕ) (r t : ℝ) := t^(n+1) * Real.exp (-t) * sinc (r*t)

theorem radial_at (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    radialTerm n r =ᵐ[volume.restrict (Ioi 0)] fun t => (term n r t).im / r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := (show 0 < t from ht).ne'
  rw [radialTerm, sinc, if_neg (mul_ne_zero hr h), term_im, pow_succ]
  field_simp
  ring

theorem radial_int (n : ℕ) (r : ℝ) :
    Integrable (radialTerm n r) (volume.restrict (Ioi 0)) := by
  by_cases hr : r = 0
  · subst r
    refine (term_int (n+1) 0).norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [term_norm _ _ (le_of_lt ht), radialTerm]
  exact ((term_int n r).im.div_const r).congr (radial_at n hr).symm

theorem radial_moment (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (∫ t in Ioi (0:ℝ), radialTerm n r t) = ((n.factorial:ℂ) / den r ^ (n+1)).im / r := by
  rw [integral_congr_ae (radial_at n hr), integral_div, ← laplace]
  exact congrArg (fun x : ℝ => x/r) (integral_im (term_int n r))

end LJ.Laplace
end
