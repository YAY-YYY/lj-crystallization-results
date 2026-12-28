import LJ.Edge.GainWeighted

/-! A rational checker for weighted inequalities on pairs of supports. -/
noncomputable section
namespace LJ.Edge.Gain

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

theorem Quad.scale {R W Z : ℝ} (h : Quad R W Z) {c : ℝ} (hc : 0 ≤ c) :
    Quad (c*R) (c*W) (c*Z) := by
  intro r s hr hs
  linear_combination c * h r s hr hs

def disc (R W F : ℕ) : Bool :=
  F+W < R && 4*F*W ≤ (R-(F+W))^2

/-- The test is equivalent for F > 0 to bounding F by the square of the
positive part of √R − √W when W > 0. Only sufficiency is needed. -/
theorem disc_sound {R W F : ℕ} {Z : ℝ} (he : disc R W F = true)
    (hq : Quad R W Z) : (F:ℝ) ≤ Z := by
  simp only [disc,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨hlt,hd⟩ := he
  have hs : 0 < (R:ℝ) - (F+W) := sub_pos.mpr (by exact_mod_cast hlt)
  have h4 : 4*(F:ℝ)*W ≤ ((R:ℝ)-(F+W))^2 := by
    have hm := (Nat.cast_le (α:=ℝ)).mpr hd
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_sub hlt.le,Nat.cast_add] at hm
    exact hm
  have hr : 0 ≤ 2*(F:ℝ) := by positivity
  have hm := hq (2*F) (R-(F+W)) hr hs.le
  apply (mul_le_mul_iff_of_pos_left (mul_pos (add_pos_of_nonneg_of_pos hr hs) hs)).mp
  linear_combination hm + (F:ℝ)*h4

def different (k j a b p n : ℕ) (t : ℤ) : Bool :=
  t ≤ 0 || (0 < a && 0 < b &&
    disc (n*(a*b*sepCount k j)) (k*j*a*b*p) (n*(k*a+j*b)*t.toNat))

theorem different_sound {k j a b p n : ℕ} {t : ℤ} {e f : ℝ}
    (hn : 0 < n) (hk : 0 < k) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ht : different k j a b p n t = true)
    (hq : Quad ((a:ℝ)*b*sepCount k j) (k*(j:ℝ)*a*b*((p:ℝ)/n))
      ((k*(a:ℝ)+j*(b:ℝ))*(a*e+b*f))) : (t:ℝ) ≤ a*e+b*f := by
  simp only [different,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases ht with ht|⟨⟨ha,hb⟩,hd⟩
  · exact (Int.cast_nonpos.mpr ht).trans (by positivity)
  have hnr := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have hq' := hq.scale hnr.le
  have hw : (n:ℝ)*(k*(j:ℝ)*a*b*((p:ℝ)/n)) = k*(j:ℝ)*a*b*p := by
    field_simp
  rw [hw] at hq'
  have hq'' : Quad (↑(n*(a*b*sepCount k j):ℕ)) (↑(k*j*a*b*p:ℕ))
      (n*((k*(a:ℝ)+j*(b:ℝ))*(a*e+b*f))) := by
    push_cast
    exact hq'
  have hh := disc_sound hd hq''
  push_cast at hh
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < (n:ℝ)*(k*(a:ℝ)+j*(b:ℝ)))).mp
  have ht' : (t:ℝ) ≤ (t.toNat:ℝ) := by
    exact_mod_cast Int.self_le_toNat t
  rw [mul_assoc (n:ℝ) _ (a*e+b*f)]
  exact (mul_le_mul_of_nonneg_left ht' (by positivity)).trans hh

end LJ.Edge.Gain
end
