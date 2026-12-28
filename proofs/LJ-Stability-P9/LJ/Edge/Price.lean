import LJ.Edge.Budget
import LJ.Dilate

/-! The allowed error in each triangle can be paid once per directed edge.
The third vertex is summed out before using the radial inequality. -/
noncomputable section
namespace LJ.Edge
open Finset LJ.Stability
open scoped Classical

def excess (A : Star) (U : Budget) : Cost :=
  fun r s t => A.C r s t - U.side r s t

def fee (A : Star) (U : Budget) (r : ℝ) : ℝ := A.fee r + U.charge r

structure Priced (A : Star) (U : Budget) (d : ℝ) : Prop where
  budget : U.Valid d
  cyclic : Cyclic (excess A U) d

variable {A : Star} {U : Budget} {d q : ℝ}

theorem Priced.dilate (h : Priced A U d) (hd : 0 < d) (hq : 1 ≤ q) :
    Priced (A.dilate q) (U.dilate q) d := by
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

theorem Priced.cone_le (h : Priced A U d) {X : Finset E} (hs : Sep d X) :
    ∑ x ∈ X, cone A.C X x ≤ pairs X U.charge := by
  have he := cone_nonpos hs h.cyclic
  have heq : (∑ x ∈ X, cone (excess A U) X x) =
      (∑ x ∈ X, cone A.C X x) - ∑ x ∈ X, cone U.side X x := by
    simp only [cone,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    unfold corner
    split <;> simp [excess]
  rw [heq] at he
  exact (sub_nonpos.mp he).trans (h.budget.bound hs)

theorem Priced.pairs_nonneg (h : Priced A U d) {X : Finset E} (hs : Sep d X) :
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

/-- Energy interface with an arbitrary positive radial kernel. -/
theorem Priced.energy (h : Priced A U d) {K : ℝ → ℝ} {H L b : ℝ}
    (hk : NonnegSum K) (hH : 0 ≤ H) (hL : 0 < L)
    (hc : ∀ r, d ≤ r → K r + H * fee A U r ≤ L * V r)
    (hp : K 0 + H * A.price ≤ 2*L*b)
    (X : Finset E) (hs : Sep d X) :
    -(X.card:ℝ)*b ≤ Stability.energy X := by
  have h1 := mul_le_mul_of_nonneg_left (h.pairs_nonneg hs) hH
  have h2 := diagonal hk X
  have h3 := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg X.card)
  have h4 : pairs X K + H * pairs X (fee A U) ≤ L * pairs X V := by
    simp only [pairs,row,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    by_cases ne : x = y
    · simp [ne]
    simp only [ne, if_false]
    exact hc _ (hs _ hx _ hy ne)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * L by positivity)
  unfold Stability.energy
  linarith only [h1,h2,h3,h4]

end LJ.Edge
end
