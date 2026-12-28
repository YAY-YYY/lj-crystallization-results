import LJ.Double.Price
import LJ.Q.Combine

namespace LJ.Double
open LJ.Tri LJ.IP LJ.Stability LJ.Mix Finset LJ.Q
variable {W : Axis} {U : Edge.Budget} {T : Term}

theorem sound_nonneg (h : Sound T W U) (hw : W.Ready) (hu : Across U)
    (X : Finset E) (hX : Sep 0.762 X) :
    0 ≤ pairs X (due T W U) + X.card * (amount T:ℝ) := by
  have hc : Global T.A.qStar U := by
    refine ⟨hu,?_⟩
    change Cyclic _ 0.762
    rw [← h.cutoff]
    exact h.accepted.cyclic (by rw [h.cutoff]; norm_num)
  let Z := T.A.qStar.dilate (T.q W)
  let D := U.dilate (T.q W)
  have hd : Global Z D := hc.dilate Bond.d_pos (h.ge hw)
  have hp := mul_nonneg (Int.cast_nonneg (R:=ℝ) |>.mpr h.hH.le) (hd.pairs_nonneg hX)
  have h1 : pairs X (due T W U) = (T.H:ℝ) * pairs X (Edge.fee Z D) := by
    simp only [pairs,row,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases he : x = y
    · simp [he]
    · simp only [he,if_false,due,armFee,Edge.fee,mul_add]
      rfl
  have h2 : (amount T:ℝ) = T.H * Z.price := by
    change (amount T:ℝ) = T.H * T.A.qStar.price
    rw [Data.qPrice_eq,amount,Int.cast_mul]
  rw [h1,h2]
  linarith only [hp]

theorem all_nonneg {ts : List Term} (h : Eligible W U ts) (hw : W.Ready) (hu : Across U)
    (X : Finset E) (hX : Sep 0.762 X) :
    0 ≤ pairs X (fees W U ts) + X.card * (mass ts:ℝ) := by
  induction ts with
  | nil => simp [pairs,row,fees,mass]
  | cons T ts ih =>
    have ht := sound_nonneg (h T List.mem_cons_self) hw hu X hX
    have hs := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have he : pairs X (fees W U (T::ts)) = pairs X (due T W U) + pairs X (fees W U ts) := by
      simp only [pairs,row,← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hx : x = y <;> simp [hx,fees]
    rw [he,mass,Int.cast_add]
    linarith

structure Witness (W : Axis) (U : Edge.Budget) (ts : List Term) : Prop where
  ready : W.Ready
  valid : Eligible W U ts
  budget : Across U
  spec : ∀ t, 0 ≤ t → 0 ≤ ev W.p t
  fits : Majorizes W U ts
  floor : 8.85 ≤ boundValue W ts

variable {W : Axis} {U : Edge.Budget} {ts : List Term}

namespace Witness

theorem separated (h : Witness W U ts) (X : Finset E) (hX : Sep 0.762 X) :
    -(X.card:ℝ) * boundValue W ts ≤ energy X := by
  have hL : (0:ℝ) < W.L := Int.cast_pos.mpr h.ready.hL
  have ht := all_nonneg h.valid h.ready h.budget X hX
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
end LJ.Double
