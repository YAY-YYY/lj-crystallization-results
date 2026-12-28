import LJ.Q.Forms
import LJ.Mix.Combine

/-! An upper bound for the least stability constant, including the payment
for each third vertex in the radial inequality. -/
namespace LJ.Q
open LJ.Tri LJ.IP LJ.Stability LJ.Mix Finset

def topCost (W : Axis) (ts : List Term) : ℤ := atZero W.p 0 + mass ts
noncomputable def boundValue (W : Axis) (ts : List Term) : ℝ := topCost W ts / (2*(W.L:ℝ))

theorem exact_bound {W : Axis} {ts : List Term} (h : W.Ready) {u v : ℕ} (hv : 0 < v)
    (hc : topCost W ts * v = 2 * W.L * (u:ℤ)) : boundValue W ts = (u:ℝ)/v := by
  have hL : (0:ℝ) < W.L := Int.cast_pos.mpr h.hL
  rw [boundValue,div_eq_div_iff (by positivity) (by positivity),mul_comm (u:ℝ)]
  exact_mod_cast hc

def Majorizes (W : Axis) (U : Edge.Budget) (ts : List Term) := ∀ r, 0.762 ≤ r →
  K W.p 0 (r/W.scale) + fees W U ts r ≤ W.L * V r

structure Witness (W : Axis) (U : Edge.Budget) (ts : List Term) : Prop where
  ready : W.Ready
  valid : Eligible W U ts
  budget : U.Valid 0.762
  spec : ∀ t, 0 ≤ t → 0 ≤ ev W.p t
  fits : Majorizes W U ts
  floor : 8.85 ≤ boundValue W ts

variable {W : Axis} {U : Edge.Budget} {ts : List Term}

namespace Witness

theorem separated (h : Witness W U ts) (X : Finset E) (hX : Sep 0.762 X) :
    -(X.card:ℝ) * boundValue W ts ≤ energy X := by
  have hL : (0:ℝ) < W.L := Int.cast_pos.mpr h.ready.hL
  have ht := h.valid.nonneg h.ready h.budget X hX
  have hk := diagonal (K := fun r => K W.p 0 (r/W.scale)) (K_posSum h.spec W.scale) X
  rw [zero_div,K_zero] at hk
  have hp : pairs X (fun r => K W.p 0 (r/W.scale)) + pairs X (fees W U ts) ≤
      (W.L:ℝ)*pairs X V := by
    simp only [pairs,row,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    by_cases e : x = y
    · simp [e]
    · simp only [e,if_false]
      exact h.fits _ (hX _ hx _ hy e)
  have hv : (2*(W.L:ℝ)) * boundValue W ts = atZero W.p 0 + (mass ts:ℝ) := by
    rw [boundValue,mul_div_cancel₀ _ (by positivity),topCost,Int.cast_add]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(W.L:ℝ) by positivity)
  unfold energy
  linarith only [ht,hk,hp,congrArg ((X.card:ℝ) * ·) hv]

theorem samples (h : Witness W U ts) (X : Finset E) :
    -(X.card:ℝ) * boundValue W ts ≤ energy X :=
  reduce_to_sep h.floor h.separated X

theorem upper (h : Witness W U ts) : B ≤ boundValue W ts :=
  stability_le h.samples

theorem bounded (h : Witness W U ts) : BddAbove levels := by
  refine ⟨boundValue W ts, ?_⟩
  rintro _ ⟨X,hX,rfl⟩
  exact level_le hX (h.samples X)

theorem strict (h : Witness W U ts) {b : ℝ} (hb : boundValue W ts < b)
    {X : Finset E} (hX : X.Nonempty) : -(X.card:ℝ)*b < energy X := by
  have hc := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hX)
  exact (mul_lt_mul_of_neg_left hb (neg_lt_zero.mpr hc)).trans_le (h.samples X)

end Witness
end LJ.Q
