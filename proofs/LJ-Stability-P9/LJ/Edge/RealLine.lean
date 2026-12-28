import LJ.Edge.Discount
import LJ.Mix.Test

/-! A ramp is used on the squared, dilated radius. Its terminal zero
value also handles the unbounded last interval. -/
namespace LJ.Edge
open LJ.Mix LJ.Tri

structure Line where
  c : ℤ
  m : ℤ
  n : ℕ
  left : Bool
  right : Bool

namespace Line

def lastOK (R : Ramp) (T : Term) (l d : ℕ) : Bool :=
  match R.knots.getLast? with
  | none => false
  | some p => decide (p.1 * (1000000*d) ≤ Ramp.X * (T.S*l))

def matchesRamp (L : Line) (o : Offer) (T : Term) (l d : ℕ) (u : Option ℕ) : Bool :=
  match u with
  | none => decide (L.c = 0) && decide (L.m = 0) && lastOK o.ramp T l d
  | some b => o.ramp.exactLine (T.S*l) (T.S*b) (1000000*d) L.c L.m L.n

variable {L : Line} {o : Offer} {T : Term} {l d : ℕ} {u : Option ℕ} {X y : ℝ}

theorem last_val {R : Ramp} (hr : R.ready = true) (hd : 0 < d)
    (ht : lastOK R T l d = true) (hl : (↑(T.S*l):ℝ)/(↑(1000000*d:ℕ):ℝ) ≤ y) :
    R.val y = 0 := by
  unfold lastOK at ht
  cases he : R.knots.getLast? with
  | none => simp [he] at ht
  | some p =>
    simp only [he,decide_eq_true_eq] at ht
    obtain ⟨ys,hk⟩ := List.getLast?_eq_some_iff.mp he
    apply Ramp.val_after (a:=p.1) (b:=p.2) (pre:=ys) hr hk
    refine le_trans ?_ hl
    rw [div_le_div_iff₀ Ramp.X_pos (by positivity)]
    rw [mul_comm _ (Ramp.X:ℝ)]
    exact_mod_cast ht

theorem ramp_val (hr : o.ramp.ready = true) (hd : 0 < d) (hs : 0 < T.S)
    (hx : Region l d u X) (hy : y^2 = (T.S:ℝ)*X/1000000)
    (hc : L.matchesRamp o T l d u = true) :
    o.ramp.val (y^2) = ((L.c:ℝ) + L.m*y^2) / L.n := by
  have hpos : (0:ℝ) < T.S := Nat.cast_pos.mpr hs
  have hden : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hi (j : ℕ) : (↑(T.S*j):ℝ) / (↑(1000000*d:ℕ):ℝ) = T.S*((j:ℝ)/d)/1000000 := by
    push_cast
    ring
  have hl : (↑(T.S*l):ℝ) / (↑(1000000*d:ℕ):ℝ) ≤ y^2 := by
    rw [hi,hy]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 hpos.le) (by norm_num)
  cases u with
  | none =>
    simp only [matchesRamp,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [last_val hr hd hc.2 hl,hc.1.1,hc.1.2]
    simp
  | some b =>
    apply Ramp.exactLine_eq hr hc hl
    rw [hi,hy]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hx.2 b rfl) hpos) (by norm_num)

end Line

theorem physical_sq {W : Axis} (T : Term) (hw : W.Ready) (r : ℝ) :
    (T.q W*r)^2 = T.S*(r/W.scale)^2/1000000 := by
  have hh := T.radius_sq hw r
  unfold radius at hh
  linarith only [hh]

end LJ.Edge
