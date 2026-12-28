import LJ.ThetaEst

/-! Two-sided Poisson control for each shifted Gaussian, including all reciprocal-lattice terms. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open Theta

def eps := (1:ℝ)/10^20
def T := (1:ℝ)/16

theorem eps_nn : 0 < eps := by norm_num [eps]
theorem eps_one : eps < 1 := by norm_num [eps]
theorem T_pos : 0 < T := by norm_num [T]

def row (v x : ℝ) := ∑' n, bump v x n

theorem peak_fine {v : ℝ} (h : 51 ≤ v) : peak v ≤ 1+eps := by
  have p : exp (-v) ≤ 1/10^22 := by
    rw [exp_neg,← one_div,one_div_le_one_div (by positivity) (by norm_num)]
    have k := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 51
    rw [← exp_nat_mul] at k
    norm_num at k
    exact (le_trans (by norm_num) k).trans (exp_le_exp.mpr h)
  have q : exp (-3*v) ≤ exp (-v) := by rw [exp_le_exp];linarith
  refine (peak_geom (by linarith)).trans (add_le_add le_rfl ?_)
  rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
  unfold eps
  linarith

open Complex in
theorem row_error {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |row (π/a) x/√a-1| ≤ peak (π*a)-1 := by
  let f (n : ℤ) := Complex.exp (-(π:ℂ) * (a:ℂ) * n^2 + 2 * (π:ℂ) * (-I * x) * n)
  have h (n : ℤ) : ‖f n‖ = bump (π*a) 0 n := by simp [f,Complex.norm_exp,sq,bump]
  have hs : Summable fun n => ‖f n‖ := by
    simp_rw [h]
    exact centered_summable (by positivity)
  have he := Complex.tsum_exp_neg_quadratic (by simpa using ha : 0 < (a:ℂ).re) (-I*x)
  have eq : (∑' n : ℤ, f n) = (↑(row (π/a) x/√a):ℂ) := by
    rw [Complex.ofReal_div,Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le,row,Complex.ofReal_tsum]
    push_cast
    refine he.trans ?_
    simp only [bump,Complex.ofReal_exp]
    push_cast
    have e : I * (-I * (x:ℂ)) = x := by rw [← mul_assoc,mul_neg,I_mul_I];simp
    simp only [e,neg_div]
    ring
  have hf : Summable f := hs.of_norm
  let g (n : ℤ) := if n = 0 then (0:ℂ) else f n
  have hg : Summable (fun n => ‖g n‖) := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hs
    by_cases t : i = 0 <;> simp [g,t]
  have h₁ : ∑' n, g n = (↑(row (π/a) x/√a-1:ℝ):ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,← eq,hf.tsum_eq_add_tsum_ite 0]
    rw [show f 0 = 1 by simp [f],add_sub_cancel_left]
  have h₂ : ∑' n, ‖g n‖ = peak (π*a)-1 := by
    have u : peak (π*a) = ∑' n, ‖f n‖ := by simp_rw [h];rfl
    rw [u,hs.tsum_eq_add_tsum_ite 0,show f 0 = 1 by simp [f],norm_one,add_sub_cancel_left]
    exact tsum_congr (fun n => by by_cases t : n = 0 <;> simp [g,t])
  have b := norm_tsum_le_tsum_norm hg
  rw [h₁,h₂,Complex.norm_real,Real.norm_eq_abs] at b
  exact b

theorem row_bounds {v : ℝ} (p : 0 < v) (h : v ≤ 3/16) (x : ℝ) :
    (1-eps)*√(π/v) ≤ row v x ∧ row v x ≤ (1+eps)*√(π/v) := by
  have a : 0 < π/v := by positivity
  have e : 51 ≤ π*(π/v) := by
    rw [← mul_div_assoc,le_div_iff₀ p,← sq]
    linarith [pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2]
  have r := row_error a x
  rw [div_div_cancel₀ pi_pos.ne',abs_le] at r
  rw [← le_div_iff₀ (sqrt_pos.mpr a),← div_le_iff₀ (sqrt_pos.mpr a)]
  constructor <;> linarith [peak_fine e]

end LJ.Ewald
end
