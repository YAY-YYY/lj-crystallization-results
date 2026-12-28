import LJ.Mix.Forms

/-! Add the positive angular forms to a single radial kernel and
take the supremum only after obtaining a uniform numerical witness. -/
namespace LJ.Mix
open LJ.Tri LJ.IP LJ.Stability Finset

def total (W : Axis) (ts : List Term) : ℤ := atZero W.p 0 + cost ts
noncomputable def value (W : Axis) (ts : List Term) : ℝ := total W ts / (2*(W.L:ℝ))

def Fits (W : Axis) (ts : List Term) := ∀ r, 0.762 ≤ r →
  K W.p 0 (r/W.scale) + fee W ts r ≤ W.L * V r

structure Certificate (W : Axis) (ts : List Term) : Prop where
  ready : W.Ready
  valid : Valid W ts
  spec : ∀ t, 0 ≤ t → 0 ≤ ev W.p t
  fits : Fits W ts
  floor : 8.85 ≤ value W ts

variable {W : Axis} {ts : List Term}

theorem val_lt (h : W.Ready) {u v : ℕ} (hv : 0 < v)
    (hc : total W ts * v < 2 * W.L * (u:ℤ)) : value W ts < (u:ℝ)/v := by
  have hL : (0:ℝ) < W.L := Int.cast_pos.mpr h.hL
  rw [value,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm (u:ℝ)]
  exact_mod_cast hc

theorem val_ge (h : W.Ready) {u v : ℕ} (hv : 0 < v)
    (hc : 2 * W.L * (u:ℤ) ≤ total W ts * v) : (u:ℝ)/v ≤ value W ts := by
  have hL : (0:ℝ) < W.L := Int.cast_pos.mpr h.hL
  rw [value,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (u:ℝ)]
  exact_mod_cast hc

namespace Certificate

theorem separated (h : Certificate W ts) (X : Finset E) (hX : Sep 0.762 X) :
    -(X.card:ℝ) * value W ts ≤ energy X := by
  have hL : (0:ℝ) < W.L := Int.cast_pos.mpr h.ready.hL
  have ht := h.valid.nonneg h.ready X hX
  have hk := diagonal (K := fun r => K W.p 0 (r/W.scale)) (K_posSum h.spec W.scale) X
  rw [zero_div,K_zero] at hk
  have hp : pairs X (fun r => K W.p 0 (r/W.scale)) + pairs X (fee W ts) ≤
      (W.L:ℝ)*pairs X V := by
    simp only [pairs,row,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    by_cases e : x = y
    · simp [e]
    · simp only [e,if_false]
      exact h.fits _ (hX _ hx _ hy e)
  have hv : (2*(W.L:ℝ)) * value W ts = atZero W.p 0 + (cost ts:ℝ) := by
    rw [value,mul_div_cancel₀ _ (by positivity),total,Int.cast_add]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(W.L:ℝ) by positivity)
  unfold energy
  linarith only [ht,hk,hp,congrArg ((X.card:ℝ) * ·) hv]

theorem samples (h : Certificate W ts) (X : Finset E) :
    -(X.card:ℝ) * value W ts ≤ energy X :=
  reduce_to_sep h.floor h.separated X

theorem upper (h : Certificate W ts) : B ≤ value W ts :=
  stability_le h.samples

theorem bounded (h : Certificate W ts) : BddAbove levels := by
  refine ⟨value W ts, ?_⟩
  rintro _ ⟨X,hX,rfl⟩
  exact level_le hX (h.samples X)

theorem strict (h : Certificate W ts) {b : ℝ} (hb : value W ts < b)
    {X : Finset E} (hX : X.Nonempty) : -(X.card:ℝ)*b < energy X := by
  have hc := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hX)
  exact (mul_lt_mul_of_neg_left hb (neg_lt_zero.mpr hc)).trans_le (h.samples X)

end Certificate
end LJ.Mix
