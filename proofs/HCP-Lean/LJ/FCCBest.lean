import LJ.FCBounds
import LJ.FCC3
import LJ.FCC6
import LJ.Locate
import LJ.HeatIntegral

/-! Uniform exclusion of an undistorted FCC stack at every scale. -/
noncomputable section
namespace LJ.FCC
open Exact

def X := (A 6 / A 3) ^ (1/3:ℝ)

theorem box : (144539/10000:ℝ) ≤ A 3 ∧ A 3 ≤ 144545/10000 ∧
    (1213188/100000:ℝ) ≤ A 6 ∧ A 6 ≤ 121319/10000 := by
  have h₁ := fcBound (by decide) (by decide) fc3
  have h₂ := fcBound (by decide) (by decide) fc6
  norm_num [grid,K] at h₁ h₂
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem A3 : 0 < A 3 := by linarith [box.1]
theorem A6 : 0 < A 6 := by linarith [box.2.2.1]

theorem X_pos : 0 < X := Real.rpow_pos_of_pos (div_pos A6 A3) _
theorem X_cube : X^3 = A 6/A 3 := by
  rw [X,← Real.rpow_mul_natCast (div_pos A6 A3).le]
  norm_num

theorem X_box : X ∈ Set.Icc (943/1000) (944/1000) := by
  obtain ⟨ha,hb,hc,hd⟩ := box
  exact Set.Ioo_subset_Icc_self (squeeze_cube X_pos A3 X_cube (by norm_num)
    (by linarith) (by linarith))

theorem V_scale (x : ℝ) (s : Site) :
    V (x*R s) = 1/x^6*term 6 s - 2/x^3*term 3 s := by
  rw [V,term,term,mul_pow,mul_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem V_summable (x : ℝ) : Summable (fun s => V (x*R s)) := by
  simp_rw [V_scale]
  exact ((summable (j := 6) (by decide)).mul_left _).sub ((summable (j := 3) le_rfl).mul_left _)

theorem V_sum (x : ℝ) :
    (∑' s, V (x*R s)) = 1/x^6*A 6 - 2/x^3*A 3 := by
  simp_rw [V_scale]
  rw [((summable (j := 6) (by decide)).mul_left _).tsum_sub
    ((summable (j := 3) le_rfl).mul_left _),tsum_mul_left,tsum_mul_left]
  rfl

theorem strict (x : ℝ) : -(17222/1000) < ∑' s, V (x*R s) := by
  have he : (A 3)^2 < (17222/1000)*A 6 := by
    have h := pow_le_pow_left₀ A3.le box.2.1 2
    linarith [box.2.2.1]
  rw [V_sum]
  apply lt_of_mul_lt_mul_left _ A6.le
  have hn := sq_nonneg (A 6/x^3-A 3)
  have eq : A 6 * (1/x^6*A 6 - 2/x^3*A 3) = (A 6/x^3-A 3)^2-(A 3)^2 := by ring
  rw [eq]
  linarith only [he,hn]

theorem at_X : (∑' s, V (X*R s)) = -(A 3)^2 / A 6 := by
  rw [V_sum,show X^6=(X^3)^2 by ring,X_cube]
  have ha := A3
  have hb := A6
  field_simp
  ring

end LJ.FCC
end
