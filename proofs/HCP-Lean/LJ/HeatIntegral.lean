import LJ.Heat
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The pair potential as a difference of two integrable heat kernels. -/
noncomputable section
namespace LJ
open MeasureTheory Real Set

def V (q : ℝ) := 1/q^6 - 2/q^3

namespace Theta

def mono (n : ℕ) (q t : ℝ) := t^n * exp (-(q*t))

theorem mono_int (n : ℕ) {q : ℝ} (hq : 0 < q) : IntegrableOn (mono n q) (Ioi 0) := by
  simpa [mono,neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < (n:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl hq

theorem mono_formula (n : ℕ) {q : ℝ} (hq : 0 < q) :
    (∫ t in Ioi (0:ℝ), mono n q t) = (n.factorial:ℝ)/q^(n+1) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < (n:ℝ)+1) hq
  rw [Gamma_nat_eq_factorial] at he
  rw [add_sub_cancel_right, ← Nat.cast_succ, Real.rpow_natCast] at he
  simpa [mono,one_div,mul_comm,div_eq_mul_inv] using he

def cost (q t : ℝ) := mono 2 q t - (1/120)*mono 5 q t

theorem cost_int {q : ℝ} (hq : 0 < q) : IntegrableOn (cost q) (Ioi 0) :=
  (mono_int 2 hq).sub ((mono_int 5 hq).const_mul _)

theorem cost_formula {q : ℝ} (hq : 0 < q) :
    (∫ t in Ioi (0:ℝ), cost q t) = -V q := by
  unfold cost V
  rw [integral_sub (mono_int 2 hq) ((mono_int 5 hq).const_mul _),integral_const_mul,
    mono_formula 2 hq,mono_formula 5 hq]
  norm_num [Nat.factorial]
  ring

theorem cost_upper (q s t : ℝ) :
    cost (q+s) t ≤ (t^2*exp (-(s*t))*weight t) * exp (-t*q) := by
  unfold cost mono
  rw [show -((q+s)*t) = -(s*t)+-t*q by ring, exp_add]
  have he := mul_le_mul_of_nonneg_left
    (show 1-t^3/120 ≤ weight t from le_max_left _ _)
    (by positivity : 0 ≤ t^2*exp (-(s*t))*exp (-t*q))
  linarith

def window (T q : ℝ) : ℝ → ℝ := (Iic T).indicator (mono 1 q)
def cut (T z : ℝ) := (1 - (1+T*z^2)*exp (-(T*z^2)))/z^4

theorem window_int (T : ℝ) {q : ℝ} (hq : 0 < q) : IntegrableOn (window T q) (Ioi 0) :=
  (mono_int 1 hq).indicator measurableSet_Iic

theorem cut_formula {T z : ℝ} (hT : 0 ≤ T) (hz : 0 < z) :
    (∫ t in Ioi (0:ℝ), window T (z^2) t) = cut T z := by
  let F (t : ℝ) := -((1+t*z^2)*exp (-(t*z^2)))/z^4
  have hd (x : ℝ) : HasDerivAt F (mono 1 (z^2) x) x := by
    have h := (hasDerivAt_id' x).mul_const (z^2)
    convert (((h.const_add 1).mul h.neg.exp).neg.div_const (z^4)) using 1
    simp only [mono, mul_comm (z^2) x]
    field_simp
    ring
  rw [window,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm,Ioi_inter_Iic,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by unfold mono;fun_prop) _ _)]
  simp [F,cut]
  ring

end Theta
end LJ
end
