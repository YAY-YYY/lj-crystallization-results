import LJ.Tight.Blich
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Cap integrals reduce to polynomial antiderivatives, including tangencies. -/
noncomputable section
namespace LJ.Stability.Bond.Refined
open Finset Filter
open scoped Classical RealInnerProductSpace

open MeasureTheory Set

def mono (j : ℕ) (f : ℝ → ℝ) : ℝ := ∫ x in Ioc (0:ℝ) 2, f x * x^j

def prim (j : ℕ) (A B y : ℝ) : ℝ :=
  A*y^(j+1)/(j+1) + B*y^(j+2)/(j+2)

def gate (A B l : ℝ) : ℝ → ℝ := (Iic l).indicator (fun x => (A+B*x)/a^2)

theorem gate_apply (A B l x : ℝ) :
    gate A B l x = if x ≤ l then (A+B*x)/a^2 else 0 := by
  simp only [gate,Set.indicator,Set.mem_Iic]

theorem prim_eq (j : ℕ) (A B y : ℝ) :
    (∫ x in (0:ℝ)..y, (A+B*x)/a^2*x^j) = prim j A B y/a^2 := by
  have e (x : ℝ) : (A+B*x)/a^2*x^j = (A*x^j + B*x^(j+1))/a^2 := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow,zero_pow (by omega : j+1 ≠ 0),zero_pow (by omega : j+1+1 ≠ 0)]
  simp only [prim,Nat.cast_add,Nat.cast_one]
  ring

theorem gate_eq (j : ℕ) (A B l : ℝ) :
    (fun x => gate A B l x * x^j) = (Iic l).indicator (fun x => (A+B*x)/a^2*x^j) := by
  funext x
  exact (Set.indicator_mul_left _ (fun x => (A+B*x)/a^2) (fun x => x^j)).symm

theorem gate_int (j : ℕ) (A B l : ℝ) :
    IntegrableOn (fun x => gate A B l x * x^j) (Ioc 0 2) volume := by
  rw [gate_eq]
  exact (((Continuous.integrableOn_Icc (by fun_prop))).mono_set Ioc_subset_Icc_self).indicator
    measurableSet_Iic

theorem gate_mono (j : ℕ) (A B l : ℝ) (hl : l ≤ 2) :
    mono j (gate A B l) = prim j A B (max 0 l)/a^2 := by
  have he : Ioc 0 (max 0 l) = Ioc 0 l := by
    rcases le_total 0 l with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h,Set.Ioc_self,Set.Ioc_eq_empty (not_lt_of_ge h)]
  unfold mono
  rw [gate_eq,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,Set.inter_comm,Set.Ioc_inter_Iic,inf_eq_right.mpr hl,
    ← prim_eq,intervalIntegral.integral_of_le (le_max_left _ _),he]

def capF (R r x : ℝ) := profile ((R-r)^2+2*R*r*x)
def cut (R r b : ℝ) := (b^2-(R-r)^2)/(2*R*r)
def H (R r b : ℝ) := max 0 (b^2-(R-r)^2)

theorem cap_meas (R r : ℝ) : Measurable (capF R r) :=
  meas_profile.comp (Continuous.measurable (f:=fun x => (R-r)^2+2*R*r*x) (by fun_prop))

theorem cap_abs (R r x : ℝ) : |capF R r x| ≤ 1 := profile_abs _

theorem cut_max {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (b : ℝ) :
    max 0 (cut R r b) = H R r b / (2*R*r) := by
  rw [cut,H,← max_div_div_right (by positivity),zero_div]

theorem cut_bound {R r b : ℝ} (hb : 0 < b) (hR : b ≤ R) (hr : 0 < r) :
    cut R r b ≤ 2 := by
  have hp := hb.trans_le hR
  rw [cut,div_le_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ hb.le (hR.trans (le_add_of_nonneg_right hr.le)) 2]

theorem cap_eq {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (x : ℝ) :
    capF R r x =
      gate (a^2-(R-r)^2) (-(2*R*r)) (cut R r a) x +
      gate ((R-r)^2) (2*R*r) (cut R r c) x := by
  have he (b : ℝ) : x ≤ cut R r b ↔ (R-r)^2+2*R*r*x ≤ b^2 := by
    rw [cut,le_div_iff₀ (by positivity)]
    constructor <;> intro <;> linarith
  simp only [capF,profile,gate_apply,he]
  have hp := a_pos
  split
  next h =>
    rw [if_pos (h.trans (pow_le_pow_left₀ c_pos.le ca.le 2))]
    field_simp
    ring
  next h =>
    split
    · field_simp
      ring
    · ring

theorem cap_mono {R r : ℝ} (hR : a ≤ R) (hr : 0 < r) (j : ℕ) :
    mono j (capF R r) =
      prim j (a^2-(R-r)^2) (-(2*R*r)) (H R r a/(2*R*r))/a^2 +
      prim j ((R-r)^2) (2*R*r) (H R r c/(2*R*r))/a^2 := by
  have hp := a_pos.trans_le hR
  have e : capF R r = fun x =>
      gate (a^2-(R-r)^2) (-(2*R*r)) (cut R r a) x +
      gate ((R-r)^2) (2*R*r) (cut R r c) x := funext (cap_eq hp hr)
  rw [e,mono]
  simp only [add_mul]
  rw [integral_add (gate_int j _ _ _) (gate_int j _ _ _)]
  exact congrArg₂ (· + ·)
    ((gate_mono j _ _ _ (cut_bound a_pos hR hr)).trans (by rw [cut_max hp hr]))
    ((gate_mono j _ _ _ (cut_bound c_pos (ca.le.trans hR) hr)).trans (by rw [cut_max hp hr]))

end LJ.Stability.Bond.Refined
end
