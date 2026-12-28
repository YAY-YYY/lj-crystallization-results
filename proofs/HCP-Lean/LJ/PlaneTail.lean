import LJ.Inside

/-! Rational budget for the square shells of the planar tails. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

open Finset

def unit (x : ℝ) := 1/(x+1)^6 + 1/x^6 + 1/(x+2)^6
def price (n : ℕ) := 8*((n:ℝ)+1)*unit n

private theorem trade {x : ℝ} (hx : 36 ≤ x) :
    28/(x+1)^5 ≤ 7/x^4-7/(x+1)^4 := by
  have hp : 0 < x := by linarith
  rw [le_sub_iff_add_le,show 28/(x+1)^5+7/(x+1)^4 = (28+7*(x+1))/(x+1)^5 by
    field_simp;ring,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_nonneg x,pow_pos hp 3,hp]

theorem price_step (n : ℕ) (hn : 36 ≤ n) :
    price n ≤ 7/(n:ℝ)^4 - 7/((n:ℝ)+1)^4 := by
  have h : (36:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have a : 1/((n:ℝ)+2)^6 ≤ 1/((n:ℝ)+1)^6 := by gcongr; linarith
  have b : 1/(n:ℝ)^6 ≤ (3/2)/((n:ℝ)+1)^6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e := pow_le_pow_left₀ (a:=(n:ℝ)+1) (b:=37/36*n) (by positivity) (by linarith) 6
    rw [mul_pow] at e
    linarith only [e,pow_nonneg hp.le 6]
  apply le_trans _ (trade h)
  have e : unit n ≤ (7/2)/((n:ℝ)+1)^6 := by unfold unit; simp only [div_eq_mul_inv] at a b ⊢; linarith only [a,b]
  refine (mul_le_mul_of_nonneg_left e (show 0 ≤ 8*((n:ℝ)+1) by positivity)).trans_eq ?_
  field_simp
  ring

theorem price_base : (∑ n ∈ range 30, price (6+n)) + 7/(36:ℝ)^4 ≤ 409/100000 := by
  norm_num [price,unit,sum_range_succ]

theorem price_sum (N : ℕ) : (∑ n ∈ range N, price (6+n)) ≤ 409/100000 := by
  rcases le_total N 30 with h|h
  · refine (sum_le_sum_of_subset_of_nonneg (range_mono h) ?_).trans
      ((le_add_of_nonneg_right (by norm_num : 0 ≤ 7/(36:ℝ)^4)).trans price_base)
    intros
    unfold price unit
    positivity
  suffices (∑ n ∈ range N, price (6+n)) + 7/(↑(6+N:ℕ):ℝ)^4 ≤ 409/100000 from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction N,h using Nat.le_induction with
  | base => simpa using price_base
  | succ n h ih =>
    have p := price_step (6+n) (by omega)
    rw [sum_range_succ,← Nat.add_assoc,Nat.cast_add (6+n) 1,Nat.cast_one]
    linarith

end LJ.Screen
end
