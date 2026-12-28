import LJ.Tight.Count

/-! A finite telescoping estimate after successively removing the farthest point. -/
noncomputable section
namespace LJ.Stability.Bond.Refined
open Finset Filter
open scoped Classical RealInnerProductSpace


def charge (m : ℕ) : ℝ :=
  if m ≤ 7600 then (m:ℝ)/7^6 else 7600/7^6 + 484/7600 - 484/(m:ℝ)

theorem charge_ge {m : ℕ} (h : 7600 ≤ m) :
    charge m = 7600/7^6 + 484/7600 - 484/(m:ℝ) := by
  rcases eq_or_lt_of_le h with h|h
  · subst m; norm_num [charge]
  · rw [charge,if_neg (not_le_of_gt h)]

theorem charge_le (m : ℕ) : 40*charge m ≤ 5.2 := by
  by_cases h : m ≤ 7600
  · rw [charge,if_pos h]
    have hh : (m:ℝ) ≤ 7600 := by exact_mod_cast h
    linarith
  · rw [charge,if_neg h]
    linarith [show (0:ℝ) ≤ 484/m by positivity]

theorem charge_step {r : ℝ} (hr : 7 ≤ r) {m : ℕ} (hc : (m:ℝ)+1 ≤ 22*r^3) :
    charge m + 1/r^6 ≤ charge (m+1) := by
  by_cases h : m+1 ≤ 7600
  · rw [charge,if_pos (by omega),charge,if_pos h,Nat.cast_add,Nat.cast_one]
    linarith [one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hr 6)]
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrp : 0 < r := by linarith
  have hb : 1/r^6 ≤ 484/((m:ℝ)+1)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ (by positivity) hc 2]
  have ht : 484/((m:ℝ)+1)^2 ≤ 484/(m:ℝ) - 484/((m:ℝ)+1) := by
    rw [div_sub_div _ _ hp.ne' (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hp]
  rw [charge_ge (by omega),charge_ge (by omega),Nat.cast_add,Nat.cast_one]
  linarith only [hb,ht]

theorem sep_sub {X Y : Finset E} (hs : Sep d X) (hy : Y ⊆ X) : Sep d Y :=
  fun x hx y hy' => hs x (hy hx) y (hy hy')

theorem tail_six (X : Finset E) (hs : Sep d X) (hr : ∀ z ∈ X, 7 ≤ ‖z‖) :
    (∑ z ∈ X, 1/‖z‖^6) ≤ charge X.card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hx : X.Nonempty
    · obtain ⟨z,hz,hm⟩ := X.exists_max_image (fun x => ‖x‖) hx
      have hc := ball_count hs (hr z hz) hm
      have hn := ih (X.erase z) (erase_ssubset hz) (sep_sub hs (erase_subset _ _))
        (fun w hw => hr w (mem_erase.mp hw).2)
      rw [← sum_erase_add X _ hz]
      rw [← card_erase_add_one hz,Nat.cast_add,Nat.cast_one] at hc
      exact (add_le_add_right hn _).trans
        ((charge_step (m:=(X.erase z).card) (hr z hz) hc).trans_eq (by rw [card_erase_add_one hz]))
    · rw [not_nonempty_iff_eq_empty.mp hx]
      norm_num [charge]

theorem demand_far {r s : ℝ} (hr : 7 ≤ r) (hs : s ≤ 1) :
    demand 1 r s ≤ 40*(1/r^6) := by
  have hp : 0 < r := by linarith
  have hh : 0 ≤ 1/r^7 - 1/r^13 := sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide)))
  refine (show demand 1 r s ≤ demand 1 r 1 from ?_).trans ?_
  · unfold demand
    gcongr
  · rw [demand]
    have ht : 12*(1/r^7) ≤ (12/7)*(1/r^6) := by
      rw [← mul_div_assoc,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hp.le 6)]
    rw [mul_div_assoc 2]
    unfold K
    linarith [show 0 ≤ 1/r^13 by positivity,show 0 ≤ 1/r^12 by positivity,
      show 0 ≤ 1/r^6 by positivity]

theorem tail {n : E} (hn : ‖n‖ = 1) {X : Finset E} (hs : Sep d X)
    (hr : ∀ z ∈ X, 7 ≤ ‖z‖) : (∑ z ∈ X, pay 1 n z) ≤ 5.2 := by
  calc
    _ ≤ ∑ z ∈ X, 40*(1/‖z‖^6) := by
      refine sum_le_sum fun z hz => demand_far (hr z hz) ?_
      exact (abs_le.mp (cosine_le hn (lt_of_lt_of_le (by norm_num) (hr z hz)))).2
    _ = 40 * ∑ z ∈ X, 1/‖z‖^6 := (mul_sum _ _ _).symm
    _ ≤ 40*charge X.card := mul_le_mul_of_nonneg_left (tail_six X hs hr) (by norm_num)
    _ ≤ 5.2 := charge_le _

end LJ.Stability.Bond.Refined
end
