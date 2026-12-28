import Mathlib.Data.Real.Pi.Bounds
import LJ.Model

/-! Alternating Taylor lower bounds, valid on the nonnegative real axis. -/
noncomputable section
namespace LJ.Edge.Slope
open Set Real

def defect : ℕ → ℝ → ℝ
  | 0, x => 1 - cos x
  | 1, x => x - sin x
  | n+2, x => x^(n+2) / (n+2).factorial - defect n x

theorem at_zero (n : ℕ) : defect n 0 = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [defect]
  | one => simp [defect]
  | more n h _ => simp [defect,h]

theorem power_term (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y^(n+1) / (n+1).factorial) (x^n / n.factorial) x := by
  convert ((hasDerivAt_id' x).pow (n+1)).div_const ((n+1).factorial:ℝ) using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel,mul_one]
  exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr n.succ_ne_zero)).symm

theorem deriv_next (n : ℕ) (x : ℝ) :
    HasDerivAt (defect (n+1)) (defect n x) x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact (hasDerivAt_id' x).sub (hasDerivAt_sin x)
  | one =>
    have h : HasDerivAt (defect 0) (sin x) x := by
      simpa [defect] using (hasDerivAt_cos x).const_sub (1:ℝ)
    have q := (power_term 1 x).sub h
    simpa [defect] using q
  | more n h _ =>
    exact (power_term (n+2) x).sub h

theorem defect_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ defect n x := by
  induction n generalizing x with
  | zero => exact sub_nonneg.mpr (cos_le_one x)
  | succ n ih =>
    have hc : Continuous (defect (n+1)) := continuous_iff_continuousAt.mpr
      (fun y => (deriv_next n y).continuousAt)
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := defect n)
      (convex_Ici (0:ℝ)) hc.continuousOn
      (fun y _ => (deriv_next n y).hasDerivWithinAt)
      (fun _ hy => ih (interior_subset hy))
    simpa [at_zero] using hm (left_mem_Ici) hx hx

def lower (x : ℝ) := x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 -
  x^11/39916800 + x^13/6227020800 - x^15/1307674368000

theorem lower_le {x : ℝ} (hx : 0 ≤ x) : lower x ≤ sin x := by
  have h := defect_nonneg 15 hx
  norm_num [defect,Nat.factorial] at h
  unfold lower
  linarith

def piLow : ℝ := 3.14159265358979
def piHigh : ℝ := 3.14159265358980

theorem piLow_lt : piLow < π := by
  exact lt_trans (by norm_num [piLow]) pi_gt_d20

theorem pi_lt_high : π < piHigh := by
  exact lt_trans pi_lt_d20 (by norm_num [piHigh])

theorem rational_lower {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (h : v*piHigh ≤ lower (piLow * min u (1-u))) :
    v ≤ sin (π*u)/π := by
  let m := min u (1-u)
  have hm : 0 ≤ m := le_min hu (sub_nonneg.mpr hu')
  have hh : m ≤ 1/2 := by
    unfold m
    rcases le_total u (1-u) with e|e
    · rw [min_eq_left e]; linarith
    · rw [min_eq_right e]; linarith
  have hl := mul_nonneg (show (0:ℝ) ≤ piLow by norm_num [piLow]) hm
  have hp := pi_pos
  have he : sin (π*m) = sin (π*u) := by
    unfold m
    rcases le_total u (1-u) with e|e
    · rw [min_eq_left e]
    · rw [min_eq_right e,mul_sub,mul_one,sin_pi_sub]
  rw [le_div_iff₀ hp,← he]
  refine le_trans (mul_le_mul_of_nonneg_left pi_lt_high.le hv) (h.trans ((lower_le hl).trans ?_))
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith)
    (by nlinarith) (mul_le_mul_of_nonneg_right piLow_lt.le hm)

end LJ.Edge.Slope
end
