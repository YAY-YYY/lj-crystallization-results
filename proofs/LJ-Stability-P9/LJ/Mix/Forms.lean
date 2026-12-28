import LJ.Unconditional

/-! Positive mixtures of angular charges. Only the reference row of each
copy is changed. The triangle theorem depends only on the arm rows. -/
namespace LJ.Tri.Data

def replaceRef (A : Data) (v : List ℤ) : Data :=
  { A with w := fun k i j =>
      if i = A.refIndex then v.getD j 0 else A.w k i j }

theorem Certified.replaceRef {A : Data} (ha : A.Certified) (v : List ℤ) :
    (A.replaceRef v).Certified := by
  refine ⟨ha.basis,?_,ha.boxes⟩
  intro i j hi hj t ht
  have hi' : i ≤ A.grid.size := hi
  have hj' : j ≤ A.grid.size := hj
  have ni : i ≠ A.refIndex := by unfold refIndex; omega
  have nj : j ≠ A.refIndex := by unfold refIndex; omega
  change A.grid.coeff i j t = _
  rw [ha.matches_grid i j hi' hj' t ht]
  simp only [transform,gram,Data.replaceRef,ni,nj,if_false]
  rfl

end LJ.Tri.Data

namespace LJ.Mix
open LJ.Stability LJ.Tri LJ.IP Finset

structure Term where
  A : Data
  S : ℕ
  H : ℤ

variable (T : Term) (W : Axis)

def Term.cost : ℤ := T.H * T.A.gram 0 T.A.refIndex T.A.refIndex
noncomputable def Term.q : ℝ := Real.sqrt T.S / W.s
noncomputable def Term.val (r : ℝ) : ℝ := T.H * T.A.star.fee (T.q W * r)

structure Term.Valid : Prop where
  certified : T.A.Certified
  cutoff : T.A.start = 0.762
  hS : W.s^2 ≤ T.S
  hH : 0 < T.H

variable {T W}

theorem Term.Valid.ge (h : T.Valid W) (hw : W.Ready) : 1 ≤ T.q W := by
  rw [Term.q,le_div_iff₀ (Nat.cast_pos.mpr hw.pos),one_mul]
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast h.hS)

theorem Term.radius_sq (T : Term) (hw : W.Ready) (r : ℝ) :
    radius (T.q W * r) ^ 2 = (T.S:ℝ) * (r / W.scale) ^ 2 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hw.pos
  rw [radius,q,Axis.scale,mul_pow,mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

theorem Term.Valid.nonneg (h : T.Valid W) (hw : W.Ready)
    (X : Finset E) (hX : Sep 0.762 X) :
    0 ≤ pairs X (T.val W) + X.card * (T.cost:ℝ) := by
  have hc : Cyclic T.A.star.C 0.762 := by
    rw [← h.cutoff]
    exact h.certified.cyclic (by rw [h.cutoff]; norm_num)
  let Z := T.A.star.dilate (T.q W)
  have hd : Cyclic Z.C 0.762 := Star.dilate_cyclic hc (by norm_num) (h.ge hw)
  have hn : pairs X (fun r => -Z.fee r) ≤ X.card * Z.price := by
    apply separated_bound hX hd
    intro x hx
    apply Z.local_bound X hx
    intros
    exact le_of_eq (neg_add_cancel _)
  have hp := mul_le_mul_of_nonneg_left hn (Int.cast_nonneg.mpr h.hH.le)
  have h1 : pairs X (T.val W) = -(T.H:ℝ) * pairs X (fun r => -Z.fee r) := by
    simp only [pairs,row,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases he : x = y
    · simp [he]
    · simp only [he, if_false,neg_mul_neg]
      rfl
  have h2 : (T.cost:ℝ) = T.H * Z.price := by
    change (T.cost:ℝ) = T.H * T.A.star.price
    rw [Data.price_exact,Term.cost,Int.cast_mul]
    rfl
  rw [h1,h2]
  linarith

def cost : List Term → ℤ
  | [] => 0
  | T::ts => T.cost + cost ts

noncomputable def fee (W : Axis) : List Term → ℝ → ℝ
  | [], _ => 0
  | T::ts, r => T.val W r + fee W ts r

def Valid (W : Axis) (ts : List Term) := ∀ T ∈ ts, T.Valid W

theorem Valid.nonneg {ts : List Term} (h : Valid W ts) (hw : W.Ready)
    (X : Finset E) (hX : Sep 0.762 X) :
    0 ≤ pairs X (fee W ts) + X.card * (cost ts:ℝ) := by
  induction ts with
  | nil => simp [pairs,row,fee,cost]
  | cons T ts ih =>
    have ht := (h T List.mem_cons_self).nonneg hw X hX
    have hs := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have he : pairs X (fee W (T::ts)) = pairs X (T.val W) + pairs X (fee W ts) := by
      simp only [pairs,row,← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hx : x = y <;> simp [hx,fee]
    rw [he,cost,Int.cast_add]
    linarith

end LJ.Mix
