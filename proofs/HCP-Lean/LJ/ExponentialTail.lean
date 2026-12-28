import LJ.ShortSum
import LJ.Tail

/-! A uniform exponentially small omitted fraction of the moment beyond the finite cube. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open Finset

def slack := (1:ℝ)/10^13

theorem poly_cut {z : ℝ} (h : 45 ≤ z) {k : ℕ} (hk : k ≤ 1) :
    poly k z*exp (-z) ≤ slack := by
  have p : 0 < z := by linarith
  have t : poly k z ≤ z^3 := by
    have t₁ := mul_le_mul_of_nonneg_left h (sq_nonneg z)
    have t₂ := mul_le_mul_of_nonneg_left h p.le
    interval_cases k <;> norm_num [poly] <;> linarith
  refine (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans ?_
  have a : z/45 ≤ exp ((z-45)/3) := by linarith [add_one_le_exp ((z-45)/3)]
  have f := pow_le_pow_left₀ (by positivity) a 3
  rw [div_pow,← exp_nat_mul] at f
  norm_num at f
  rw [show 3*((z-45)/3) = z-45 by ring] at f
  have g := mul_le_mul_of_nonneg_right f (exp_pos (-z)).le
  rw [← exp_add,show z-45+-z = -45 by ring,exp_neg 45] at g
  have e : (exp 45)⁻¹ ≤ 1/10^19 := by
    rw [← one_div,one_div_le_one_div (by positivity) (by norm_num)]
    have b := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 45
    rw [← exp_nat_mul] at b
    norm_num at b
    exact le_trans (by norm_num) b
  unfold slack
  linarith only [g,e]

theorem outside {k : ℕ} (hk : k ≤ 1) {b : ℝ} (h : window b) {s : Site}
    (hs : s ∉ cube 34) : late k b s ≤ slack*weight 3 k b s := by
  have p := q_outside h.pos (c := 3/5) le_rfl (by linarith [h.1]) (by decide) hs
  have a : 45 ≤ T*q b s := by unfold T;norm_num at p;linarith
  rw [late,mul_comm]
  exact mul_le_mul_of_nonneg_right (poly_cut a hk) (weight_nn _ _ h.pos s)

theorem restrict_sum (I : Finset Site) (f : Site → ℝ) :
    (∑ i ∈ I, if i ∈ I then f i else 0) = ∑ i ∈ I, f i := by
  exact sum_congr rfl fun i hi => if_pos hi

theorem tail {k : ℕ} (hk : k ≤ 1) {b : ℝ} (h : window b) :
    (∑ s ∈ cube 34, late k b s) ≤ long k b ∧
    long k b ≤ (∑ s ∈ cube 34, late k b s) + slack*M 3 k b := by
  have s := (parts hk h.pos).2.1
  refine ⟨s.sum_le_tsum _ (fun i _ => late_pos _ h.pos i),?_⟩
  let f (i : Site) := if i ∈ cube 34 then late k b i else 0
  have t : ∀ i ∉ cube 34, f i = 0 := fun _ e => if_neg e
  have v := summable_of_ne_finset_zero t
  have u := (weight_sum le_rfl k h.pos).mul_left slack
  have d (i : Site) : late k b i ≤ f i+slack*weight 3 k b i := by
    unfold f
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num [slack]) (weight_nn _ _ h.pos i))
    next e => rw [zero_add]; exact outside hk h e
  refine (s.tsum_le_tsum d (v.add u)).trans_eq ?_
  rw [v.tsum_add u,tsum_eq_sum t,tsum_mul_left,M]
  have e : (∑ i ∈ cube 34, f i) = ∑ i ∈ cube 34, late k b i := by
    exact restrict_sum _ _
  rw [e]

end LJ.Ewald
end
