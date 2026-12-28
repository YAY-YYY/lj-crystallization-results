import LJ.Q.Approved
import LJ.Mix.Forms

namespace LJ.Tri.Data

def qReplace (A : Data) (v : List ℤ) : Data :=
  { A with w := fun k i j =>
      if i = A.qRef then v.getD j 0 else A.w k i j }

theorem qPrice_eq {A : Data} :
    A.qStar.price = (A.gram 0 A.qRef A.qRef : ℝ) := by
  simp only [Stability.Star.price,qStar,gram,cast_isum,Int.cast_mul,pow_two]

end LJ.Tri.Data

namespace LJ.Q
open Tri Tri.Data

theorem Approved.replaceRef {A : Data} {U : Edge.Budget} (ha : Approved A U) (v : List ℤ) :
    Approved (A.qReplace v) U := by
  refine ⟨ha.order,ha.basis,?_,ha.boxes,ha.positive,ha.symm⟩
  intro i j hi hj t ht
  have hi' : i ≤ 2*A.grid.size := hi
  have hj' : j ≤ 2*A.grid.size := hj
  have ni : i ≠ A.qRef := by unfold qRef; omega
  have nj : j ≠ A.qRef := by unfold qRef; omega
  change A.grid.coeff i j t = _
  rw [ha.matches_grid i j hi' hj' t ht]
  simp only [transform,gram,Data.qReplace,ni,nj,if_false]
  rfl

open LJ.Stability LJ.IP LJ.Mix Finset

def amount (T : Term) : ℤ := T.H * T.A.gram 0 T.A.qRef T.A.qRef

def mass : List Term → ℤ
  | [] => 0
  | T::ts => amount T + mass ts

noncomputable def armFee (T : Term) (W : Axis) (r : ℝ) :=
  (T.H:ℝ) * T.A.qStar.fee (T.q W * r)

variable (T : Term) (W : Axis) (U : Edge.Budget)

structure Sound : Prop where
  accepted : Approved T.A U
  cutoff : T.A.start = 0.762
  hS : W.s^2 ≤ T.S
  hH : 0 < T.H

noncomputable def due (r : ℝ) : ℝ := armFee T W r + T.H * U.charge (T.q W * r)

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
    0 ≤ pairs X (due T W U) + X.card * (amount T:ℝ) := by
  have hc : Edge.Priced T.A.qStar U 0.762 := by
    refine ⟨hu,?_⟩
    rw [← h.cutoff]
    exact h.accepted.cyclic (by rw [h.cutoff]; norm_num)
  let Z := T.A.qStar.dilate (T.q W)
  let D := U.dilate (T.q W)
  have hd : Edge.Priced Z D 0.762 := hc.dilate (by norm_num) (h.ge hw)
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

theorem Eligible.nonneg {ts : List Term} (h : Eligible W U ts) (hw : W.Ready) (hu : U.Valid 0.762)
    (X : Finset E) (hX : Sep 0.762 X) :
    0 ≤ pairs X (fees W U ts) + X.card * (mass ts:ℝ) := by
  induction ts with
  | nil => simp [pairs,row,fees,mass]
  | cons T ts ih =>
    have ht := (h T List.mem_cons_self).nonneg hw hu X hX
    have hs := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have he : pairs X (fees W U (T::ts)) = pairs X (due T W U) + pairs X (fees W U ts) := by
      simp only [pairs,row,← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hx : x = y <;> simp [hx,fees]
    rw [he,mass,Int.cast_add]
    linarith

end LJ.Q
