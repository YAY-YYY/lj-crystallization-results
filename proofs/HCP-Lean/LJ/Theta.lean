import LJ.Model
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! Bounding shifted Gaussian rows by the centered reciprocal-space series. -/
noncomputable section
namespace LJ.Theta
open Real Complex Finset
open scoped Real

def bump (v x : ℝ) (n : ℤ) := Real.exp (-v * ((n:ℝ) + x)^2)
def peak (v : ℝ) := ∑' n, bump v 0 n

theorem centered_summable {v : ℝ} (hv : 0 < v) : Summable (bump v 0) := by
  have h : Summable (fun n : ℕ => bump v 0 n) := by
    refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) ?_
      (summable_geometric_of_lt_one (Real.exp_pos (-v)).le (Real.exp_lt_one_iff.mpr (by linarith)))
    intro n
    rw [bump,← Real.exp_nat_mul]
    simp only [Int.cast_natCast,add_zero,Real.exp_le_exp]
    have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    nlinarith
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨h,?_⟩
  simpa [bump] using h

theorem bump_sum {v : ℝ} (hv : 0 < v) (x : ℝ) : Summable (bump v x) := by
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) ?_
    ((centered_summable (half_pos hv)).mul_left (Real.exp (v*x^2)))
  intro i
  simp only [bump,add_zero,← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hv.le (sq_nonneg ((i:ℝ)+2*x))]

theorem shifted {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∑' n, bump (π/a) x n) ≤ Real.sqrt a * peak (π*a) := by
  let f (n : ℤ) := Complex.exp (-(π:ℂ) * (a:ℂ) * n^2 + 2 * (π:ℂ) * (-I * x) * n)
  have h (n : ℤ) : ‖f n‖ = bump (π*a) 0 n := by
    simp [f,Complex.norm_exp,sq,bump]
  have hs : Summable fun n => ‖f n‖ := by
    simp_rw [h]
    exact centered_summable (by positivity)
  have he := Complex.tsum_exp_neg_quadratic (by simpa using ha : 0 < (a:ℂ).re) (-I*x)
  have eq : (∑' n : ℤ, f n) = 1 / (Real.sqrt a : ℂ) * (↑(∑' n, bump (π/a) x n):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le,Complex.ofReal_tsum]
    push_cast
    refine he.trans ?_
    simp only [bump,Complex.ofReal_exp]
    push_cast
    have e : I * (-I * (x:ℂ)) = x := by rw [← mul_assoc,mul_neg,I_mul_I];simp
    simp only [e,neg_div]
  have hd := norm_tsum_le_tsum_norm hs
  simp_rw [h] at hd
  rw [eq,norm_mul,norm_div,norm_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ ∑' n, bump (π/a) x n from tsum_nonneg fun n => (Real.exp_pos _).le)] at hd
  rw [one_div,inv_mul_le_iff₀ (Real.sqrt_pos.mpr ha)] at hd
  exact hd

end LJ.Theta
end
