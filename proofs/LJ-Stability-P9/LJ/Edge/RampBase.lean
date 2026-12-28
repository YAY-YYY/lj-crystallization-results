import LJ.Model

/-! Nonnegative edge-price ramps on squared physical distances. -/
namespace LJ.Edge

structure Ramp where
  knots : List (ℕ × ℕ)

namespace Ramp

abbrev Knot := ℕ × ℕ
def X : ℕ := 10^10
def Y : ℕ := 10^24

theorem X_pos : 0 < (X:ℝ) := by norm_num [X]
theorem Y_pos : 0 < (Y:ℝ) := by norm_num [Y]

/-- Strictly increasing abscissae and zero ordinate at the final knot. -/
def orderedFrom : List Knot → Knot → Bool
  | [], p => p.2 == 0
  | q::qs, p => p.1 < q.1 && orderedFrom qs q

def ordered : List Knot → Bool
  | [] => true
  | p::qs => orderedFrom qs p

def ready (R : Ramp) := ordered R.knots

noncomputable def interp (p q : Knot) (x : ℝ) : ℝ :=
  ((p.2:ℝ)*(q.1-X*x) + (q.2:ℝ)*(X*x-p.1)) / (((q.1:ℝ)-p.1)*Y)

noncomputable def fromKnot (x : ℝ) : List Knot → Knot → ℝ
  | [], _ => 0
  | q::qs, p =>
    if X*x < p.1 then 0
    else if X*x < q.1 then interp p q x
    else fromKnot x qs q

noncomputable def eval (x : ℝ) : List Knot → ℝ
  | [] => 0
  | p::qs => fromKnot x qs p

/-- The physical input is the squared distance. Intervals are left-closed and
right-open. Values left of the first and at or beyond the last knot are zero. -/
noncomputable def val (R : Ramp) (x : ℝ) : ℝ := eval x R.knots

theorem ordered_pair {p q : Knot} {qs : List Knot} :
    ordered (p::q::qs) = true ↔ p.1 < q.1 ∧ ordered (q::qs) = true := by
  simp only [ordered,orderedFrom,Bool.and_eq_true,decide_eq_true_eq]

theorem eval_pair (x : ℝ) (p q : Knot) (qs : List Knot) :
    eval x (p::q::qs) =
    if X*x < p.1 then 0 else if X*x < q.1 then interp p q x else eval x (q::qs) := by
  simp only [eval,fromKnot]

theorem interp_nonneg {p q : Knot} {x : ℝ} (hp : p.1 ≤ X*x) (hq : X*x < q.1) :
    0 ≤ interp p q x := by
  apply div_nonneg
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq.le))
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp))
  · exact mul_nonneg (sub_nonneg.mpr (hp.trans hq.le)) Y_pos.le

/-- Nonnegativity does not presuppose a well-formed knot list. -/
theorem val_nonneg (R : Ramp) (x : ℝ) : 0 ≤ R.val x := by
  unfold val
  cases R.knots with
  | nil => exact le_rfl
  | cons p qs =>
    induction qs generalizing p with
    | nil => exact le_rfl
    | cons q qs ih =>
      rw [eval_pair]
      split
      · exact le_rfl
      next hp =>
        split
        · exact interp_nonneg (le_of_not_gt hp) (by assumption)
        · exact ih q

theorem earlier {p q : Knot} {qs : List Knot} (h : ordered (p::qs) = true)
    (hq : q ∈ qs) : p.1 < q.1 := by
  induction qs generalizing p with
  | nil => simp at hq
  | cons u us ih =>
    obtain ⟨hp,hu⟩ := ordered_pair.mp h
    rcases List.mem_cons.mp hq with rfl|hm
    · exact hp
    · exact hp.trans (ih hu hm)

theorem eval_next {p q : Knot} {qs : List Knot} {x : ℝ}
    (hp : p.1 < q.1) (hx : q.1 ≤ X*x) :
    eval x (p::q::qs) = eval x (q::qs) := by
  have hl := (Nat.cast_le.mpr hp.le : (p.1:ℝ) ≤ q.1).trans hx
  rw [eval_pair,if_neg (not_lt.mpr hl),if_neg (not_lt.mpr hx)]

theorem skip {pre qs : List Knot} {p : Knot} {x : ℝ}
    (h : ordered (pre ++ p::qs) = true) (hx : p.1 ≤ X*x) :
    ordered (p::qs) = true ∧ eval x (pre ++ p::qs) = eval x (p::qs) := by
  induction pre with
  | nil => exact ⟨h,rfl⟩
  | cons a pre ih =>
    cases pre with
    | nil =>
      obtain ⟨hp,hs⟩ := ordered_pair.mp h
      exact ⟨hs,eval_next hp hx⟩
    | cons b bs =>
      rw [List.cons_append,List.cons_append] at h ⊢
      obtain ⟨hab,hb⟩ := ordered_pair.mp h
      have hbp := earlier (q:=p) hb (by simp)
      obtain ⟨hp,he⟩ := ih hb
      have hbx := (Nat.cast_le.mpr hbp.le : (b.1:ℝ) ≤ p.1).trans hx
      exact ⟨hp,(eval_next hab hbx).trans he⟩

theorem val_before {R : Ramp} {p : Knot} {post : List Knot} {x : ℝ}
    (hk : R.knots = p::post) (hx : x < (p.1:ℝ)/X) : R.val x = 0 := by
  rw [val,hk]
  cases post with
  | nil => rfl
  | cons q qs =>
    rw [eval_pair,if_pos (by rw [mul_comm];exact (lt_div_iff₀ X_pos).mp hx)]

theorem val_after {R : Ramp} {pre : List Knot} {a b : ℕ} {x : ℝ}
    (hr : R.ready = true) (hk : R.knots = pre ++ [(a,b)]) (hx : (a:ℝ)/X ≤ x) :
    R.val x = 0 := by
  rw [ready,hk] at hr
  rw [val,hk]
  exact (skip (p:=(a,b)) hr (by rw [mul_comm];exact (div_le_iff₀ X_pos).mp hx)).2

theorem val_on {R : Ramp} {pre post : List Knot} {a b c d : ℕ} {x : ℝ}
    (hr : R.ready = true) (hk : R.knots = pre ++ (a,b)::(c,d)::post)
    (hl : (a:ℝ)/X ≤ x) (hh : x < (c:ℝ)/X) :
    R.val x = ((b:ℝ)*(c-X*x) + (d:ℝ)*(X*x-a)) / (((c:ℝ)-a)*Y) := by
  have hp : (a:ℝ) ≤ X*x := by rw [mul_comm];exact (div_le_iff₀ X_pos).mp hl
  have hq : X*x < (c:ℝ) := by rw [mul_comm];exact (lt_div_iff₀ X_pos).mp hh
  rw [ready,hk] at hr
  rw [val,hk,(skip (p:=(a,b)) hr hp).2,eval_pair,if_neg (not_lt.mpr hp),if_pos hq]
  rfl

theorem interp_left {p q : Knot} {x : ℝ} (hpq : p.1 < q.1) (hx : X*x = p.1) :
    interp p q x = (p.2:ℝ)/Y := by
  have hu := sub_pos.mpr (Nat.cast_lt.mpr hpq : (p.1:ℝ) < q.1)
  rw [interp,hx,sub_self,mul_zero,add_zero]
  have hv := Y_pos
  field_simp
  rw [mul_assoc]

theorem interp_right {p q : Knot} {x : ℝ} (hpq : p.1 < q.1) (hx : X*x = q.1) :
    interp p q x = (q.2:ℝ)/Y := by
  have hu := sub_pos.mpr (Nat.cast_lt.mpr hpq : (p.1:ℝ) < q.1)
  rw [interp,hx,sub_self,mul_zero,zero_add]
  have hv := Y_pos
  field_simp
  rw [mul_assoc]

theorem eval_at {p : Knot} {post : List Knot} {x : ℝ}
    (hr : ordered (p::post) = true) (hx : X*x = p.1) : eval x (p::post) = (p.2:ℝ)/Y := by
  cases post with
  | nil =>
    simp only [ordered,orderedFrom,beq_iff_eq] at hr
    rw [eval,fromKnot,hr,Nat.cast_zero,zero_div]
  | cons q qs =>
    have hpq := (ordered_pair.mp hr).1
    have hq : X*x < (q.1:ℝ) := hx.trans_lt (Nat.cast_lt.mpr hpq)
    rw [eval_pair,if_neg (not_lt.mpr hx.ge),if_pos hq,interp_left hpq hx]

theorem val_at {R : Ramp} {pre post : List Knot} {p : Knot} (hr : R.ready = true)
    (hk : R.knots = pre ++ p::post) : R.val ((p.1:ℝ)/X) = (p.2:ℝ)/Y := by
  have he : (X:ℝ)*((p.1:ℝ)/X) = p.1 := mul_div_cancel₀ _ X_pos.ne'
  rw [ready,hk] at hr
  obtain ⟨hp,heq⟩ := skip hr he.ge
  rw [val,hk,heq,eval_at hp he]

/-- With the zero final ordinate, the interpolation formula includes both endpoints. -/
theorem val_on_closed {R : Ramp} {pre post : List Knot} {p q : Knot} {x : ℝ}
    (hr : R.ready = true) (hk : R.knots = pre ++ p::q::post)
    (hl : (p.1:ℝ)/X ≤ x) (hh : x ≤ (q.1:ℝ)/X) :
    R.val x = interp p q x := by
  have hp : (p.1:ℝ) ≤ X*x := by rw [mul_comm];exact (div_le_iff₀ X_pos).mp hl
  have hq : X*x ≤ (q.1:ℝ) := by rw [mul_comm];exact (le_div_iff₀ X_pos).mp hh
  rw [ready,hk] at hr
  obtain ⟨hr',he⟩ := skip hr hp
  rw [val,hk,he,eval_pair,if_neg (not_lt.mpr hp)]
  rcases lt_or_eq_of_le hq with h|h
  · rw [if_pos h]
  · obtain ⟨hpq,hq'⟩ := ordered_pair.mp hr'
    rw [if_neg (not_lt.mpr h.ge),eval_at hq' h,interp_right hpq h]

end Ramp
end LJ.Edge
