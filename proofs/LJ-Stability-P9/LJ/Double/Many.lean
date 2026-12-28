import LJ.Double.Payment

/-! Three or more occupants. Charge at most one copy per unordered pair. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

variable {X : Finset E} {x y v : E}

theorem large_item (hs : Sep d X) (hx : x ∈ active X v) (hy : y ∈ active X v) :
    1.09*d^2 - (if x = y then 1.09*d^2 else 0) ≤
      3*d^2*item v x y + ‖x-y‖^2 := by
  by_cases e : x = y
  · simp [e,item]
  have hm := active_mid hs hx hy e
  have hg : far ‖x-y‖ / 2 ≤ item v x y := by
    rw [item,if_neg e,show hit v (mid x y) 0.381 = 1 by rw [hit,if_pos hm],mul_one]
    gcongr
    exact le_add_of_nonneg_left (mul_nonneg (extra_nn _) (hit_nn _ _ _))
  have hh := le_max_right 0 (1.09 - ‖x-y‖^2/d^2)
  rw [if_neg e]
  unfold far at hg
  have h : 1.09 - ‖x-y‖ ^ 2/d^2 ≤ 3*item v x y := by linarith only [hg,hh]
  rw [sub_le_comm,le_div_iff₀ (pow_pos d_pos _)] at h
  linarith only [h]

theorem many (hs : Sep d X) (hk : 3 ≤ (active X v).card) :
    0.18 ≤ deficit X v + paid X v := by
  let A := active X v
  have H := sum_le_sum (s:=A) fun x hx => sum_le_sum (s:=A) fun y hy => large_item hs hx hy
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos,
    sum_add_distrib,← mul_sum] at H
  have hdiag : ∑ x ∈ A, (if x ∈ A then 1.09*d^2 else 0) = A.card*(1.09*d^2) := by
    rw [sum_congr rfl (fun x hx => if_pos hx),sum_const,nsmul_eq_mul]
  rw [hdiag,Bond.pair_sq A v] at H
  change 3 ≤ A.card at hk
  have hk' : (3:ℝ) ≤ A.card := by exact_mod_cast hk
  have hp := paid_nn A v
  have hdef : D*deficit X v = ∑ x ∈ A, ‖x-v‖^2 - ((A.card:ℝ)-1)*D := deficit_eq _ _
  have he : 0.09*((A.card:ℝ)-1)*A.card ≤
      3 * paid A v + A.card * deficit X v := by
    unfold D d at hdef
    unfold d at H
    unfold paid
    linarith only [H,congrArg ((A.card:ℝ)*·) hdef,sq_nonneg ‖∑ x ∈ A, (x-v)‖]
  refine le_trans ?_ (add_le_add le_rfl (paid_mono (active_sub X v) v))
  change 0.18 ≤ deficit X v + paid A v
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < A.card)
  nlinarith only [he,hk',hp]

end LJ.Double
end
