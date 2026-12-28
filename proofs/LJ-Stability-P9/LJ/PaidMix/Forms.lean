import LJ.Mix.Forms
import LJ.Edge.Accepted
import LJ.Edge.Price

/-! Positive mixtures whose copies share an edge budget before dilation.
The row at the center may change independently in every copy. -/
namespace LJ.Edge
open Tri Tri.Data

theorem Accepted.replaceRef {A : Data} {U : Budget} (ha : Accepted A U) (v : List ℤ) :
    Accepted (A.replaceRef v) U := by
  refine ⟨ha.basis,?_,ha.boxes,ha.positive,ha.symm⟩
  intro i j hi hj t ht
  have hi' : i ≤ A.grid.size := hi
  have hj' : j ≤ A.grid.size := hj
  have ni : i ≠ A.refIndex := by unfold refIndex; omega
  have nj : j ≠ A.refIndex := by unfold refIndex; omega
  change A.grid.coeff i j t = _
  rw [ha.matches_grid i j hi' hj' t ht]
  simp only [transform,gram,Data.replaceRef,ni,nj,if_false]
  rfl

end LJ.Edge

namespace LJ.PaidMix
open LJ.Stability LJ.Tri LJ.IP LJ.Mix Finset

variable (T : Term) (W : Axis) (U : Edge.Budget)

structure Sound : Prop where
  accepted : Edge.Accepted T.A U
  cutoff : T.A.start = 0.762
  hS : W.s^2 ≤ T.S
  hH : 0 < T.H

noncomputable def due (r : ℝ) : ℝ := T.val W r + T.H * U.charge (T.q W * r)

noncomputable def fees (W : Axis) (U : Edge.Budget) : List Term → ℝ → ℝ
  | [], _ => 0
  | T::ts, r => due T W U r + fees W U ts r

def Eligible (W : Axis) (U : Edge.Budget) (ts : List Term) := ∀ T ∈ ts, Sound T W U

variable {T W U}

theorem Sound.ge (h : Sound T W U) (hw : W.Ready) : 1 ≤ T.q W := by
  rw [Term.q,le_div_iff₀ (Nat.cast_pos.mpr hw.pos),one_mul]
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast h.hS)

theorem Sound.nonneg (h : Sound T W U) (hw : W.Ready) (hu : U.Valid 0.762)
    (X : Finset E) (hX : Sep 0.762 X) :
    0 ≤ pairs X (due T W U) + X.card * (T.cost:ℝ) := by
  have hc : Edge.Priced T.A.star U 0.762 := by
    refine ⟨hu,?_⟩
    rw [← h.cutoff]
    exact h.accepted.cyclic (by rw [h.cutoff]; norm_num)
  let Z := T.A.star.dilate (T.q W)
  let D := U.dilate (T.q W)
  have hd : Edge.Priced Z D 0.762 := hc.dilate (by norm_num) (h.ge hw)
  have hp := mul_nonneg (Int.cast_nonneg (R:=ℝ) |>.mpr h.hH.le) (hd.pairs_nonneg hX)
  have h1 : pairs X (due T W U) = (T.H:ℝ) * pairs X (Edge.fee Z D) := by
    simp only [pairs,row,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases he : x = y
    · simp [he]
    · simp only [he,if_false,due,Term.val,Edge.fee,mul_add]
      rfl
  have h2 : (T.cost:ℝ) = T.H * Z.price := by
    change (T.cost:ℝ) = T.H * T.A.star.price
    rw [Data.price_exact,Term.cost,Int.cast_mul]
    rfl
  rw [h1,h2]
  linarith only [hp]

theorem Eligible.nonneg {ts : List Term} (h : Eligible W U ts) (hw : W.Ready) (hu : U.Valid 0.762)
    (X : Finset E) (hX : Sep 0.762 X) :
    0 ≤ pairs X (fees W U ts) + X.card * (cost ts:ℝ) := by
  induction ts with
  | nil => simp [pairs,row,fees,cost]
  | cons T ts ih =>
    have ht := (h T List.mem_cons_self).nonneg hw hu X hX
    have hs := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have he : pairs X (fees W U (T::ts)) = pairs X (due T W U) + pairs X (fees W U ts) := by
      simp only [pairs,row,← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hx : x = y <;> simp [hx,fees]
    rw [he,cost,Int.cast_add]
    linarith

end LJ.PaidMix
