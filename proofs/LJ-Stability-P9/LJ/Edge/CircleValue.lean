import LJ.SepBlich
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A clipped affine cosine and the price of a third point relative to an oriented edge. -/
noncomputable section
namespace LJ.Edge

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

/-- Length of the projection normal to the edge, using side lengths. -/
def rho (r s w : ℝ) := Real.sqrt (s^2-(r^2+s^2-w^2)^2/(4*r^2))

def h (a b r s w : ℝ) :=
  1 - 2*((1-a)*s^2 + a*w^2 - a*(1-a)*r^2 + b^2)/d^2

def k (b r s w : ℝ) := 4*b*rho r s w/d^2

def wave (u v θ : ℝ) := max 0 (u+v*Real.cos θ)

def avg (f : ℝ → ℝ) := (2*π)⁻¹ * ∫ θ in (0:ℝ)..2*π, f θ

/-- Oriented price. Distances are r = |x-y|, s = |x-z| and w = |y-z|. -/
def P (a b r s w : ℝ) := avg (wave (h a b r s w) (k b r s w))

def endpoint (a b r : ℝ) := max 0 (1 - 2*(a^2*r^2 + b^2)/d^2)

def cost (a b r : ℝ) := 1 - endpoint a b r - endpoint (1-a) b r

/-- Symmetric price for the two orientations. -/
def price (a b r s w : ℝ) := (P a b r s w + P a b r w s)/2

theorem price_symm (a b r s w : ℝ) : price a b r s w = price a b r w s := by
  rw [price,price,add_comm]

theorem wave_cont (u v : ℝ) : Continuous (wave u v) := by unfold wave;fun_prop

theorem wave_nn (u v θ : ℝ) : 0 ≤ wave u v θ := le_max_left _ _

theorem wave_periodic (u v : ℝ) : Function.Periodic (wave u v) (2*π) := by
  intro θ
  simp only [wave,Real.cos_add_two_pi]

theorem avg_shift (u v φ : ℝ) :
    avg (fun θ => wave u v (θ-φ)) = avg (wave u v) := by
  rw [avg,avg,intervalIntegral.integral_comp_sub_right]
  have he := (wave_periodic u v).intervalIntegral_add_eq (-φ) 0
  rw [zero_add,neg_add_eq_sub] at he
  rw [zero_sub,he]

theorem P_nonneg (a b r s w : ℝ) : 0 ≤ P a b r s w := by
  exact mul_nonneg (by positivity : 0 ≤ (2*π)⁻¹)
    (intervalIntegral.integral_nonneg (by positivity) (fun θ _ => wave_nn _ _ θ))

theorem price_nonneg (a b r s w : ℝ) : 0 ≤ price a b r s w :=
  div_nonneg (add_nonneg (P_nonneg _ _ _ _ _) (P_nonneg _ _ _ _ _)) (by norm_num)

theorem wave_lower (u v : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 π) :
    (u*t + v*Real.sin t)/π ≤ avg (wave u v) := by
  have h0 : -t ≤ t := by linarith [ht.1]
  have h1 : (∫ θ in -t..t, u+v*Real.cos θ) = 2*(u*t+v*Real.sin t) := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,integral_cos,Real.sin_neg,smul_eq_mul]
    ring
  have h2 : (∫ θ in -t..t, u + v*Real.cos θ) ≤ ∫ θ in -t..t, wave u v θ := by
    apply intervalIntegral.integral_mono h0
      (by apply Continuous.intervalIntegrable;fun_prop) ((wave_cont u v).intervalIntegrable _ _)
    intro θ
    exact le_max_right _ _
  have h3 : (∫ θ in -t..t, wave u v θ) ≤ ∫ θ in -π..π, wave u v θ :=
    intervalIntegral.integral_mono_interval (neg_le_neg ht.2) h0 ht.2
      (Filter.Eventually.of_forall (fun θ => wave_nn u v θ))
      ((wave_cont u v).intervalIntegrable _ _)
  have h4 := (wave_periodic u v).intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π = π by ring,zero_add] at h4
  rw [avg,← div_eq_inv_mul,div_le_div_iff₀ Real.pi_pos (by positivity)]
  have h5 := (le_of_eq h1.symm).trans (h2.trans (h3.trans_eq h4))
  linarith only [mul_le_mul_of_nonneg_right h5 Real.pi_pos.le]

/-- Lower minorant obtained by retaining only an arc of half-width t. -/
theorem P_lower (a b r s w : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 π) :
    (h a b r s w * t + k b r s w * Real.sin t)/π ≤ P a b r s w :=
  wave_lower _ _ ht

theorem P_ge_h (a b r s w : ℝ) : h a b r s w ≤ P a b r s w := by
  have hh := P_lower a b r s w (t:=π) ⟨Real.pi_pos.le,le_rfl⟩
  rw [Real.sin_pi,mul_zero,add_zero,mul_div_cancel_right₀ _ Real.pi_pos.ne'] at hh
  exact hh

end LJ.Edge
end
