import LJ.Tight.Clip

/-! Three exact polynomial moments with one common positive denominator. -/
noncomputable section
namespace LJ.Stability.Bond.Refined
open Finset Filter
open scoped Classical RealInnerProductSpace


def m0 (C R r U W : ℝ) := 24*r^2*R^2 * (U^2 + 2*C^2*W - W^2)
def m1 (C R r U W : ℝ) := 4*r*R * (U^3 + 3*C^2*W^2 - W^3)
def m2 (C _R _r U W : ℝ) := U^4 + 4*C^2*W^3 - W^4

theorem prim_zero (j : ℕ) (A B : ℝ) : prim j A B 0 = 0 := by
  rw [prim,zero_pow (by omega : j+1 ≠ 0),zero_pow (by omega : j+2 ≠ 0)];ring

theorem moment_setup {R r : ℝ} (hR : a ≤ R) (hr : 0 < r) (j : ℕ) :
    mono j (capF R r) =
      prim j (H R r a) (-(2*R*r)) (H R r a/(2*R*r))/a^2 +
      prim j (c^2-H R r c) (2*R*r) (H R r c/(2*R*r))/a^2 := by
  rw [cap_mono hR hr]
  apply congrArg₂ (· + ·)
  · unfold H
    rcases le_total 0 (a^2-(R-r)^2) with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h,zero_div,prim_zero,prim_zero]
  · unfold H
    rcases le_total 0 (c^2-(R-r)^2) with h|h
    · rw [max_eq_right h,sub_sub_cancel]
    · rw [max_eq_left h,zero_div,prim_zero,prim_zero]

def den (R r : ℝ) := 96*a^2*R^3*r^3
theorem den_pos {R r : ℝ} (hR : a ≤ R) (hr : 0 < r) : 0 < den R r := by
  have ha := a_pos
  have hp := ha.trans_le hR
  unfold den
  positivity

theorem moment0 {R r : ℝ} (hR : a ≤ R) (hr : 0 < r) :
    mono 0 (capF R r) = m0 c R r (H R r a) (H R r c) / den R r := by
  have ha := a_pos
  have hp := ha.trans_le hR
  rw [moment_setup hR hr,m0,den,prim,prim]
  norm_num
  field_simp
  ring

theorem moment1 {R r : ℝ} (hR : a ≤ R) (hr : 0 < r) :
    mono 1 (capF R r) = m1 c R r (H R r a) (H R r c) / den R r := by
  have ha := a_pos
  have hp := ha.trans_le hR
  rw [moment_setup hR hr,m1,den,prim,prim]
  norm_num
  field_simp
  ring

theorem moment2 {R r : ℝ} (hR : a ≤ R) (hr : 0 < r) :
    mono 2 (capF R r) = m2 c R r (H R r a) (H R r c) / den R r := by
  have ha := a_pos
  have hp := ha.trans_le hR
  rw [moment_setup hR hr,m2,den,prim,prim]
  norm_num
  field_simp
  ring

end LJ.Stability.Bond.Refined
end
