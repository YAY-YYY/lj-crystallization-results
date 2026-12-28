import LJ.Peak
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-! Uniform rational control of the two shifted rows on the contributing time interval. -/
noncomputable section
namespace LJ.Theta
open Real

theorem ratio {v : ℝ} (hv : 3/2 ≤ v) : exp (-3*v) ≤ 12/1000 := by
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 9
  rw [← exp_nat_mul] at h
  have he : exp (9*1) ≤ exp (3*v) ^ 2 := by rw [← exp_nat_mul,exp_le_exp];push_cast;linarith
  norm_num at h he
  nlinarith [h.trans he,exp_pos (3*v)]

theorem cubic {v : ℝ} (hv : 0 < v) : exp (-v) * v^3 ≤ 27/exp 1^3 := by
  have e : v/3 ≤ exp (v/3-1) := by linarith [add_one_le_exp (v/3-1)]
  have he := pow_le_pow_left₀ (by positivity) e 3
  rw [← exp_nat_mul] at he
  push_cast at he
  rw [show 3*(v/3-1) = v-3 by ring,exp_sub] at he
  rw [exp_neg,← exp_nat_mul]
  push_cast
  rw [mul_one]
  have hp := exp_pos 3
  have hv' := exp_pos v
  rw [div_pow, div_le_div_iff₀ (by norm_num) hp] at he
  rw [inv_mul_eq_div,div_le_div_iff₀ hv' hp]
  linarith

def coeff (a : ℝ) := (2832/1000000:ℝ)*a^6

theorem peak_upper {a t : ℝ} (ha : 0 < a) (hu : a ≤ 1135/1000)
    (ht : 0 < t) (h : t ≤ 5) :
    peak (π^2/(t*a^2)) ≤ 1 + coeff a * t^3 := by
  let v := π^2/(t*a^2)
  have hp := pi_pos
  have hv : 3/2 ≤ v := by
    rw [show v = π^2/(t*a^2) from rfl, le_div_iff₀ (by positivity)]
    have hl := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2
    have hr := mul_le_mul h (pow_le_pow_left₀ ha.le hu 2) (sq_nonneg _) (by norm_num)
    linarith
  have hv' : 0 < v := by linarith
  refine (peak_geom hv').trans (add_le_add le_rfl ?_)
  have hd : 0 < 1-exp (-3*v) := by linarith [ratio hv]
  rw [← mul_div_assoc,div_le_iff₀ hd]
  have ht' : 0 < coeff a * t^3 := by unfold coeff;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (988:ℝ)/1000 ≤ 1-exp (-3*v) by linarith [ratio hv]) ht'.le)
  apply le_of_mul_le_mul_right _ (pow_pos hv' 3)
  have he : coeff a*t^3*(988/1000)*v^3 = 2832/1000000*(988/1000)*π^6 := by
    unfold coeff v
    field_simp
    ring
  rw [he,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (cubic hv') (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hlow := mul_le_mul (pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 6)
    (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3) (by norm_num) (by positivity)
  linarith

end LJ.Theta
end
