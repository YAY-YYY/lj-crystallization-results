import LJ.Trace
import LJ.HeatIntegral

/-! Exact short and long parts of the inverse-cube moment and its first vertical moment. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open MeasureTheory

def poly (k : ℕ) (z : ℝ) := 1+z+z^2/2+k*z^3/6
def density (k : ℕ) (b : ℝ) (s : Site) (t : ℝ) :=
  t^(2+k)/(2+k).factorial * vert s^k * heat b t s
def early (k : ℕ) (b : ℝ) (s : Site) := ∫ t in Ioc (0:ℝ) T, density k b s t
def late (k : ℕ) (b : ℝ) (s : Site) :=
  weight 3 k b s * (poly k (T*q b s)*exp (-(T*q b s)))
def correction (k : ℕ) : ℝ := if k = 0 then T^3/6 else 0

theorem density_cont (k : ℕ) (b : ℝ) (s : Site) : Continuous (density k b s) := by
  unfold density heat;fun_prop

theorem density_pos (k : ℕ) (b : ℝ) (s : Site) {t : ℝ} (h : 0 ≤ t) :
    0 ≤ density k b s t := by
  unfold density heat
  have := vert_nn s
  positivity

theorem early_pos (k : ℕ) (b : ℝ) (s : Site) : 0 ≤ early k b s :=
  setIntegral_nonneg measurableSet_Ioc (fun _ ht => density_pos _ _ _ ht.1.le)

theorem late_pos (k : ℕ) {b : ℝ} (h : 0 < b) (s : Site) : 0 ≤ late k b s := by
  have t := T_pos
  have r := q_nn s h.le
  exact mul_nonneg (weight_nn _ _ h s) (mul_nonneg (by unfold poly;positivity) (exp_pos _).le)

theorem early_origin (k : ℕ) (b : ℝ) (hk : k ≤ 1) :
    early k b origin = correction k := by
  rw [early,← intervalIntegral.integral_of_le T_pos.le]
  interval_cases k
  · simp [density,heat,Nat.factorial,correction]
    ring
  simp [density,vert,layer,flag,origin,correction]

def primitive (k : ℕ) (b : ℝ) (s : Site) (t : ℝ) :=
  -weight 3 k b s * (poly k (t*q b s)*exp (-(t*q b s)))

theorem poly_deriv (k : ℕ) (u t : ℝ) :
    HasDerivAt (fun x => poly k (x*u)) (u*(1+t*u+k*(t*u)^2/2)) t := by
  have h := (hasDerivAt_id' t).mul_const u
  have g := (((h.const_add 1).add ((h.pow 2).div_const 2)).add
    (((h.pow 3).const_mul (k:ℝ)).div_const 6))
  convert g using 1
  push_cast
  ring

theorem primitive_deriv {k : ℕ} (hk : k ≤ 1) {b : ℝ} (hb : 0 < b)
    {s : Site} (hs : s ≠ origin) (t : ℝ) :
    HasDerivAt (primitive k b s) (density k b s t) t := by
  have h := (hasDerivAt_id' t).mul_const (q b s)
  have e := ((poly_deriv k (q b s) t).mul h.neg.exp).const_mul (-weight 3 k b s)
  have a := q_pos hb hs
  convert e using 1
  rw [density,heat,mul_comm (q b s) t]
  interval_cases k <;> norm_num [Nat.factorial,weight,poly] <;> field_simp <;> ring

theorem split {k : ℕ} (hk : k ≤ 1) {b : ℝ} (hb : 0 < b) (s : Site) :
    early k b s+late k b s = weight 3 k b s + if s = origin then correction k else 0 := by
  by_cases e : s = origin
  · subst s
    rw [early_origin k b hk,late,weight_origin (by decide),if_pos rfl];ring
  rw [if_neg e,add_zero,early,← intervalIntegral.integral_of_le T_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv hk hb e t)
      ((density_cont _ _ _).intervalIntegrable _ _)]
  simp [primitive,late,poly]

end LJ.Ewald
end
