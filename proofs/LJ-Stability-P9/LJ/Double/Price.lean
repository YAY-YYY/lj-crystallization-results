import LJ.Double.Global
import LJ.Edge.Price

noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

structure Global (A : Star) (U : Budget) : Prop where
  budget : Across U
  cyclic : Cyclic (excess A U) d

variable {A : Star} {U : Budget} {q : ℝ}

theorem Global.dilate (h : Global A U) (hd : 0 < d) (hq : 1 ≤ q) :
    Global (A.dilate q) (U.dilate q) := by
  refine ⟨h.budget.dilate hq,?_⟩
  intro a b c ha hb hc ht hu hv
  have hp := zero_lt_one.trans_le hq
  have hl (x : ℝ) (hx : d ≤ x) := hx.trans (le_mul_of_one_le_left (hd.le.trans hx) hq)
  have hh := h.cyclic _ _ _ (hl _ ha) (hl _ hb) (hl _ hc)
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left ht hp.le)
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hu hp.le)
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hv hp.le)
  simp only [excess,Budget.dilate,
    Star.dilate_cost hp (hd.trans_le ha) (hd.trans_le hb),
    Star.dilate_cost hp (hd.trans_le hc) (hd.trans_le ha),
    Star.dilate_cost hp (hd.trans_le hb) (hd.trans_le hc)] at *
  exact hh

theorem Global.cone_le (h : Global A U) {X : Finset E} (hs : Sep d X) :
    ∑ x ∈ X, cone A.C X x ≤ pairs X U.charge := by
  have he := cone_nonpos hs h.cyclic
  have heq : (∑ x ∈ X, cone (excess A U) X x) =
      (∑ x ∈ X, cone A.C X x) - ∑ x ∈ X, cone U.side X x := by
    simp only [cone,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    unfold corner
    split <;> simp [excess]
  rw [heq] at he
  exact (sub_nonpos.mp he).trans (h.budget X hs)

theorem Global.pairs_nonneg (h : Global A U) {X : Finset E} (hs : Sep d X) :
    0 ≤ pairs X (fee A U) + X.card * A.price := by
  have he : pairs X (fun r => -A.fee r) ≤
      ∑ x ∈ X, (A.price + cone A.C X x) := by
    apply sum_le_sum
    intro x hx
    apply A.local_bound X hx
    intros
    exact le_of_eq (neg_add_cancel _)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  have heq : pairs X (fee A U) = pairs X U.charge - pairs X (fun r => -A.fee r) := by
    simp only [pairs,row,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases e : x = y <;> simp [e,fee,add_comm]
  rw [heq]
  linarith only [he,h.cone_le hs]


end LJ.Double
end
