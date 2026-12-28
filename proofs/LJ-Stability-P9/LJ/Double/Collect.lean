import LJ.Double.Permit

/-! Sum the contributions made to one fixed true pair, allowing every
oriented trial edge of the finite sample. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

open MeasureTheory

def repair (a b : ℕ) (t : ℝ) := allowance a * extra t + allowance b * far t

def errorTerm (o : Offer) (x y u v : E) :=
  o.ramp.val (‖x-y‖^2) * avg (fun θ => item (observer o.α o.β x y θ) u v)

theorem error_nn (o : Offer) (x y u v : E) : 0 ≤ errorTerm o x y u v := by
  have h := avg_mono (g:=fun _ => (0:ℝ)) intervalIntegrable_const
      (item_int (observer_orbit o.α o.β x y).cont u v) (fun _ => item_nn _ _ _)
  rw [avg_const] at h
  exact mul_nonneg (Ramp.val_nonneg _ _) h

variable {X : Finset E} {o : Offer} {n k a b : ℕ} {zs : List Step}

theorem recover {r A : ℝ} {l : ℕ} (h : 0 < l) (hA : 0 ≤ A)
    (ha : r ≤ 2*l*allowance a) : r*(A/l)/2 ≤ allowance a*A := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr h
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (div_nonneg hA hp.le)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  field_simp
  ring

theorem Permit.collect (h : Permit o n k a b zs) (hs : Sep d X) (u v : E) :
    ∑ x ∈ X, ∑ y ∈ X, errorTerm o x y u v ≤
      if u = v then (0:ℝ) else repair a b ‖u-v‖ := by
  by_cases he : u = v
  · simp [errorTerm,item,he,avg_const]
  rw [if_neg he]
  let r (t : ℝ) (x y : E) :=
    o.ramp.val (‖x-y‖^2) * reach o.α o.β t x y (mid u v)
  have he' (x y : E) : errorTerm o x y u v ≤
      r 0.162 x y * (extra ‖u-v‖/n)/2 + r 0.381 x y * (far ‖u-v‖/k)/2 := by
    have ht := h.narrow.item_mean h.wide o.α x y u v
    rw [if_neg he] at ht
    refine (mul_le_mul_of_nonneg_left ht (Ramp.val_nonneg o.ramp (‖x-y‖^2))).trans_eq ?_
    unfold r
    ring
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ => he' x y) ?_
  simp only [sum_add_distrib,← sum_div,← sum_mul]
  exact add_le_add (recover h.narrow.pos (extra_nn _) (h.small_trace hs _))
    (recover h.wide.pos (far_nn _) (h.big_trace hs _))

theorem Permit.error_bound (h : Permit o n k a b zs) (hs : Sep d X) :
    ∑ x ∈ X, ∑ y ∈ X, ∑ u ∈ X, ∑ v ∈ X, errorTerm o x y u v ≤ pairs X (repair a b) := by
  have he : (∑ x ∈ X, ∑ y ∈ X, ∑ u ∈ X, ∑ v ∈ X, errorTerm o x y u v) =
      ∑ u ∈ X, ∑ v ∈ X, ∑ x ∈ X, ∑ y ∈ X, errorTerm o x y u v := by
    have hp := sum_comm (s:=X ×ˢ X) (t:=X ×ˢ X)
      (f:=fun r s => errorTerm o r.1 r.2 s.1 s.2)
    simpa only [sum_product] using hp
  rw [he]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => h.collect hs u v

end LJ.Double
end
