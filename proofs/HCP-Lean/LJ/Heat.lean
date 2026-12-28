import LJ.ThetaEst
import LJ.Frame

/-! Planar Gaussian bounds including the sign change of the potential. -/
noncomputable section
namespace LJ
open Real Finset

namespace Plane
variable (P : Plane)
theorem area_pos : 0 < P.area := mul_pos P.ap P.bp
theorem a_upper : P.a ≤ 1135/1000 := by linarith [P.ah]

def loc (x y : ℝ) (i j : ℤ) : ℝ :=
  (P.a*i+P.c*j+x)^2 + (P.b*j+y)^2

theorem loc_nonneg (x y : ℝ) (i j : ℤ) : 0 ≤ P.loc x y i j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

end Plane

namespace Theta

def peakAt (a t : ℝ) := peak (π^2/(t*a^2))

theorem heat (P : Plane) {t : ℝ} (ht : 0 < t) (x y : ℝ) (I J : Finset ℤ) :
    (∑ j ∈ J, ∑ i ∈ I, exp (-t*P.loc x y i j)) ≤
      π / (t * P.area) * (peakAt P.a t * peakAt P.b t) := by
  have hp : 0 ≤ peakAt P.a t := tsum_nonneg (fun n => (exp_pos _).le)
  let A := √(π/t)/P.a * peakAt P.a t
  have ha := P.ap
  have hb := P.bp
  have hA : 0 ≤ A := by unfold A;positivity
  calc
    _ ≤ ∑ j ∈ J, A * exp (-t*(P.b*j+y)^2) := by
      apply sum_le_sum
      intro j _
      simp only [Plane.loc,mul_add,add_assoc (P.a*_ : ℝ),exp_add,← sum_mul]
      exact mul_le_mul_of_nonneg_right (scaled ha ht (P.c*j+x) I) (exp_pos _).le
    _ ≤ A * (√(π/t)/P.b * peakAt P.b t) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (scaled hb ht y J) hA
    _ = _ := by
      unfold A Plane.area
      have e := Real.sq_sqrt (by positivity : 0 ≤ π/t)
      calc
        _ = √(π/t)^2/(P.a*P.b)*(peakAt P.a t * peakAt P.b t) := by ring
        _ = _ := by rw [e,div_div]

def weight (t : ℝ) := max (1 - t^3/120) 0

theorem weight_nn (t : ℝ) : 0 ≤ weight t := le_max_right _ _
theorem weight_off {t : ℝ} (h : 5 ≤ t) : weight t = 0 :=
  max_eq_right (by linarith [pow_le_pow_left₀ (by norm_num) h 3])

def profile (P : Plane) (t : ℝ) := weight t * (peakAt P.a t * peakAt P.b t)

theorem profile_le (P : Plane) {t : ℝ} (ht : 0 < t) {u v R : ℝ}
    (hu : coeff P.a ≤ u) (hv : coeff P.b ≤ v) (hr : 0 ≤ R)
    (he : (1-t^3/120)*((1+u*t^3)*(1+v*t^3)) ≤ R) : profile P t ≤ R := by
  by_cases h : 0 < 1-t^3/120
  · have hh : t ≤ 5 := by
      by_contra! h'
      linarith [pow_le_pow_left₀ (by norm_num) h'.le 3]
    have ha : peakAt P.a t ≤ 1+u*t^3 := (peak_upper P.ap P.a_upper ht hh).trans
      (by gcongr)
    have hb : peakAt P.b t ≤ 1+v*t^3 := (peak_upper P.bp P.top ht hh).trans
      (by gcongr)
    have hpa : 0 ≤ peakAt P.a t := tsum_nonneg (fun n => (exp_pos _).le)
    have hpb : 0 ≤ peakAt P.b t := tsum_nonneg (fun n => (exp_pos _).le)
    rw [profile,weight,max_eq_left h.le]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul ha hb hpb (hpa.trans ha)) h.le) he
  rw [profile,weight,max_eq_right (le_of_not_gt h),zero_mul]
  exact hr

theorem coeff_a (P : Plane) : coeff P.a ≤ 4495/1000000 := by
  unfold coeff
  linarith [pow_le_pow_left₀ P.ap.le P.ah 6]
theorem coeff_b (P : Plane) : coeff P.b ≤ 6055/1000000 := by
  unfold coeff
  linarith [pow_le_pow_left₀ P.bp.le P.top 6]

theorem uniform (P : Plane) {t : ℝ} (ht : 0 < t) : profile P t ≤ 1021/1000 := by
  apply profile_le P ht (coeff_a P) (coeff_b P) (by norm_num)
  have hh : 0 ≤ t^3 := by positivity
  nlinarith only [sq_nonneg (t^3-183/10),pow_nonneg hh 3,hh]

theorem high (P : Plane) {t : ℝ} (ht : 22/5 ≤ t) : profile P t ≤ 621/1000 := by
  apply profile_le P (by linarith) (coeff_a P) (coeff_b P) (by norm_num)
  have hh := pow_le_pow_left₀ (by norm_num) ht 3
  nlinarith only [hh, pow_le_pow_left₀ (by norm_num) hh 2, pow_le_pow_left₀ (by norm_num) hh 3]

/-- A sharper envelope whenever the two row spacings are smaller. -/
theorem improved (P : Plane) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    (h : coeff P.a + coeff P.b + d ≤ 1/120) :
    profile P t ≤ (1 - d/2*t^3)^2 := by
  apply profile_le P ht le_rfl le_rfl (sq_nonneg _)
  have ha : 0 ≤ coeff P.a := by unfold coeff;positivity
  have hb : 0 ≤ coeff P.b := by unfold coeff;positivity
  have h' : 0 ≤ coeff P.a * coeff P.b := mul_nonneg ha hb
  have e : coeff P.a * coeff P.b ≤ (coeff P.a + coeff P.b)/120 := by
    nlinarith
  have he := mul_le_mul_of_nonneg_right e (pow_nonneg ht.le 6)
  have hf := mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 3)
  linarith only [he,hf,mul_nonneg h' (pow_nonneg ht.le 9),sq_nonneg (d*t^3)]

end Theta
end LJ
end
