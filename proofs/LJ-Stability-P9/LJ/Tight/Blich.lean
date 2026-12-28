import LJ.Tight.Tail

/-! Blichfeldt's local weight. The central plateau is included at its endpoint. -/
noncomputable section
namespace LJ.Stability.Bond.Refined
open Finset Filter
open scoped Classical RealInnerProductSpace


def a : ℝ := 0.539441
def c : ℝ := 0.223559
theorem a_pos : 0 < a := by norm_num [a]
theorem c_pos : 0 < c := by norm_num [c]
theorem ca : c < a := by norm_num [a,c]
theorem ac : a + c = d := by norm_num [a,c,d]
theorem aa : 2*a^2 ≤ d^2 := by norm_num [a,d]

def profile (v : ℝ) := if v ≤ c^2 then (1:ℝ) else if v ≤ a^2 then 1-v/a^2 else 0

theorem meas_profile : Measurable profile := by
  unfold profile
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (by apply Continuous.measurable;fun_prop) measurable_const)

theorem profile_range (v : ℝ) : 0 ≤ profile v ∧ profile v ≤ 1 := by
  unfold profile
  split
  · norm_num
  next hv =>
    split
    next h =>
      have hp : 0 < v := lt_of_le_of_lt (sq_nonneg _) (lt_of_not_ge hv)
      exact ⟨sub_nonneg.mpr ((div_le_one (pow_pos a_pos 2)).mpr h),
        sub_le_self _ (div_nonneg hp.le (sq_nonneg _))⟩
    · norm_num

theorem profile_abs (v : ℝ) : |profile v| ≤ 1 := by
  rw [abs_of_nonneg (profile_range _).1]
  exact (profile_range _).2

theorem profile_out {v : ℝ} (h : a^2 ≤ v) : profile v = 0 := by
  have h1 := pow_lt_pow_left₀ ca c_pos.le (by decide : 2 ≠ 0)
  rw [profile,if_neg (not_le_of_gt (h1.trans_le h))]
  split
  next hu => rw [le_antisymm hu h,div_self (pow_pos a_pos _).ne',sub_self]
  · rfl

theorem pair_sq (X : Finset E) (w : E) :
    (∑ x ∈ X, ∑ y ∈ X, ‖x-y‖^2) =
    2*X.card*(∑ x ∈ X, ‖x-w‖^2) - 2*‖∑ x ∈ X, (x-w)‖^2 := by
  have h (x y : E) : ‖x-y‖^2 = ‖x-w‖^2 - 2*⟪x-w,y-w⟫ + ‖y-w‖^2 := by
    rw [← norm_sub_sq_real,sub_sub_sub_cancel_right]
  conv_lhs => arg 2; ext x; arg 2; ext y; rw [h]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← inner_sum,← sum_inner,real_inner_self_eq_norm_sq]
  ring

theorem pair_lower {X : Finset E} (hs : Sep d X) :
    (X.card:ℝ) * (((X.card:ℝ)-1)*d^2) ≤ ∑ x ∈ X, ∑ y ∈ X, ‖x-y‖^2 := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  have h : (∑ _ ∈ X.erase x,d^2) ≤ ∑ y ∈ X.erase x, ‖x-y‖^2 := by
    exact sum_le_sum fun y hy => pow_le_pow_left₀ d_pos.le
      (hs x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm) 2
  rw [sum_const,nsmul_eq_mul] at h
  have hc : ((X.erase x).card:ℝ)+1=X.card := by exact_mod_cast card_erase_add_one hx
  rw [← sum_erase_add X _ hx,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,← hc,
    add_sub_cancel_right]
  exact h

theorem quadratic_sum {X : Finset E} (hs : Sep d X) (w : E) :
    (∑ x ∈ X, (1-‖x-w‖^2/a^2)) ≤ 1 := by
  by_cases he : X.Nonempty
  · have hp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
    have hc : 1 ≤ (X.card:ℝ) := by exact_mod_cast card_pos.mpr he
    have h := pair_lower hs
    rw [pair_sq X w] at h
    have h1 : ((X.card:ℝ)-1)*d^2 ≤ 2*(∑ x ∈ X, ‖x-w‖^2) := by
      apply (mul_le_mul_iff_of_pos_left hp).mp
      linarith only [h,sq_nonneg (‖∑ x ∈ X, (x-w)‖)]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div]
    apply sub_le_comm.mp
    rw [le_div_iff₀ (pow_pos a_pos 2)]
    linarith only [h1,mul_le_mul_of_nonneg_left aa (sub_nonneg.mpr hc)]
  · rw [not_nonempty_iff_eq_empty.mp he];simp

theorem profile_sum {X : Finset E} (hs : Sep d X) (w : E) :
    (∑ x ∈ X, profile (‖x-w‖^2)) ≤ 1 := by
  by_cases he : ∃ x ∈ X, ‖x-w‖^2 ≤ c^2
  · obtain ⟨x,hx,hxc⟩ := he
    rw [sum_eq_single_of_mem x hx]
    · exact (profile_range _).2
    · intro y hy hyx
      have h1 : ‖x-w‖ ≤ c := by nlinarith [c_pos]
      have h2 : a ≤ ‖y-w‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub y w x
        rw [norm_sub_rev w x] at h
        linarith [hs y hy x hx hyx, ac]
      exact profile_out (pow_le_pow_left₀ a_pos.le h2 2)
  · push_neg at he
    let Y := X.filter fun x => ‖x-w‖^2 ≤ a^2
    have hsub : Y ⊆ X := filter_subset _ _
    rw [← sum_subset hsub (by
      intro x hx h
      exact profile_out (le_of_not_ge (fun q => h (mem_filter.mpr ⟨hx,q⟩))))]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (quadratic_sum (sep_sub hs hsub) w)
    intro x hx
    rw [profile,if_neg (not_le_of_gt (he x (hsub hx))),if_pos (mem_filter.mp hx).2]

end LJ.Stability.Bond.Refined
end
