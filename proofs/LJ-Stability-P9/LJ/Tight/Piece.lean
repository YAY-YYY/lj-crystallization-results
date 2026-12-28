import LJ.Tight.Local
import LJ.Cells

/-! An exact support test, then homogeneous evaluation of a cap polynomial. -/
namespace LJ.Stability.Bond.Refined.Cert
open Finset
open scoped Classical RealInnerProductSpace

open LJ.Pack

variable {e : Cfg} {t : Point} {l h : ℤ} {X Z : P} {x z : ℝ}

def inside (R b l h : ℤ) : Bool := R-b ≤ l && h ≤ R+b
def whole (R b l h : ℤ) : Bool := inside R b l h || h ≤ R-b || R+b ≤ l
def allowed (l h : ℤ) (p : Row) := whole p.R A l h && whole p.R C l h
def cap (X Z : P) (R b l h : ℤ) :=
  if inside R b l h then int (b^2) * Z^2 - (int R * Z - X)^2 else 0

theorem cap_in {R b : ℤ} (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) (hi : inside R b l h = true) :
    H R x b = (b:ℝ)^2 - (R-x)^2 := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at hi
  have hv : (R:ℝ) - b ≤ l := by exact_mod_cast hi.1
  have hw : (h:ℝ) ≤ R + (b:ℝ) := by exact_mod_cast hi.2
  apply max_eq_right
  nlinarith [mul_nonneg (sub_nonneg.mpr (hv.trans hl)) (sub_nonneg.mpr (hh.trans hw))]

theorem cap_out {R b : ℤ} (hb : 0 ≤ b) (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ))
    (hi : inside R b l h = false) (hw : whole R b l h = true) : H R x b = 0 := by
  have hp : 0 ≤ (b:ℝ) := Int.cast_nonneg.mpr hb
  simp only [whole,hi,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at hw
  apply max_eq_left
  rcases hw with h1|h1
  · have ht : (h:ℝ) ≤ R-(b:ℝ) := by exact_mod_cast h1
    exact sub_nonpos.mpr (pow_le_pow_left₀ hp (by linarith) _)
  · have ht : (R:ℝ)+b ≤ l := by exact_mod_cast h1
    rw [← neg_sq ((R:ℝ)-x)]
    exact sub_nonpos.mpr (pow_le_pow_left₀ hp (by linarith) _)

theorem rep_cap {R b : ℤ} (hb : 0 ≤ b) (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ))
    (hw : whole R b l h = true) (hx : Rep e t X (x*z)) (hz : Rep e t Z z) :
    Rep e t (cap X Z R b l h) (H R x b*z^2) := by
  unfold cap
  cases hi : inside R b l h
  · simp only [Bool.false_eq_true,if_false,cap_out hb hl hh hi hw,zero_mul]
    exact rep_zero
  · rw [if_pos rfl,cap_in hl hh hi]
    apply (((rep_int (b^2)).mul (hz.pow 2)).sub (((rep_int R).mul hz).sub hx |>.pow 2)).congr
    push_cast
    ring

theorem A_nn : 0 ≤ A := by decide
theorem C_nn : 0 ≤ C := by decide

end LJ.Stability.Bond.Refined.Cert
