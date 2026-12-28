import LJ.Score
import LJ.Loss

/-! Outward rounding for both loss terms and inward rounding for the inverse-cube mass. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


namespace Code

theorem G_pos : (0:ℝ) < G := by norm_num [G]
theorem A_pos : (0:ℝ) < A := by norm_num [A,G]

variable {m : Kind} {s : Site} {v : Dev}

theorem mass_le (m : Kind) (s : Site) :
    (mass (rad36 m s):ℝ) ≤ G * reciprocal m s := by
  refine (Exact.floor_bound _ _).1.trans_eq ?_
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,rad_eq,reciprocal]
  rw [mul_pow,mul_comm (G:ℝ),mul_div_mul_left _ _ (by positivity : (36:ℝ)^3 ≠ 0)]
  ring

theorem factor_ge (h : 72 ≤ rad36 m s) :
    G * charge (R m s) ≤ (factor (rad36 m s):ℝ) := by
  rw [factor,Nat.cast_add,Nat.cast_one]
  refine le_trans (le_of_eq ?_) (Exact.floor_bound _ _).2
  have b : 50*36^3 ≤ 22*rad36 m s^3 :=
    le_trans (by decide : 50*36^3 ≤ 22*72^3) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))
  have hr : 0 < R m s := by
    have t : (72:ℝ) ≤ rad36 m s := by exact_mod_cast h
    rw [rad_eq] at t
    linarith
  simp only [Nat.cast_mul,Nat.cast_sub b,Nat.cast_pow,Nat.cast_ofNat,rad_eq,charge]
  field_simp
  ring

theorem lift_ge (h : 72 ≤ rad36 m s) :
    G * (8/R m s^4 * drift s) ≤ (lift (rad36 m s) (bit s) s.2.2.2:ℝ) := by
  rw [lift,Nat.cast_add,Nat.cast_one]
  refine le_trans (le_of_eq ?_) (Exact.floor_bound _ _).2
  have e : (((n (bit s) s.2.2.2)^2-bit s).toNat:ℝ) = drift s := by
    have a : ((n (bit s) s.2.2.2:ℝ)^2 - (bit s:ℝ)) = drift s := by rw [n_eq,bit_eq,drift]
    have u := (drift_pos s).trans_eq a.symm
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast u)]
    push_cast
    exact a
  have hr : 0 < R m s := by
    have t : (72:ℝ) ≤ rad36 m s := by exact_mod_cast h
    rw [rad_eq] at t
    linarith
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,e,rad_eq]
  field_simp
  ring

theorem single_le (a : Controlled m v) (s : Site) :
    A*(loss m v s-48*N m v*reciprocal m s) ≤ score m v (single m s) := by
  have b := mul_le_mul_of_nonneg_right (mass_le m s) (N_pos m v)
  change _ ≤ score m v (if rad36 m s = 0 ∨ 1296 < rad36 m s then zero
    else if rad36 m s < 72 then ⟨mass (rad36 m s),0,zero.matrix⟩
    else ⟨mass (rad36 m s),lift (rad36 m s) (bit s) s.2.2.2,outer (factor (rad36 m s)) (row36 m s)⟩)
  split
  · rw [score_zero]
    exact mul_nonpos_of_nonneg_of_nonpos A_pos.le (sub_nonpos.mpr (loss_bound a s))
  split
  next h =>
    have e : (rad36 m s:ℝ) < 72 := by exact_mod_cast h
    rw [rad_eq] at e
    simp only [A,Nat.cast_mul,Nat.cast_ofNat,score,loss,if_neg (show ¬2 ≤ R m s by linarith),
      value_zero,Nat.cast_zero]
    linarith only [b]
  next h =>
    have k := le_of_not_gt h
    have e : (72:ℝ) ≤ rad36 m s := by exact_mod_cast k
    rw [rad_eq] at e
    have f := mul_le_mul_of_nonneg_right (factor_ge k) (sq_nonneg (diff m v s))
    have g := mul_le_mul_of_nonneg_right (lift_ge k) a.upos
    simp only [A,Nat.cast_mul,Nat.cast_ofNat,score,loss,if_pos (show 2 ≤ R m s by linarith),
      value_outer,row_eq]
    linarith only [b,f,g]

end Code

end LJ.Rigid
end
