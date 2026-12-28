import LJ.Curve

/-! An exact integral second divided difference of the potential. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000

open MeasureTheory

def slope (x : ℝ) := 6*(x^3-1)/x^7
def bend (x : ℝ) := (42-24*x^3)/x^8
def third (x : ℝ) := (120*x^3-336)/x^9

theorem deriv_V {x : ℝ} (h : 0 < x) : HasDerivAt V (slope x) x := by
  simpa [show Screen.J 0 = V by ext; simp [Screen.J],Screen.J',slope] using Screen.J_deriv 0 h

theorem deriv_slope {x : ℝ} (h : 0 < x) : HasDerivAt slope (bend x) x := by
  simpa [show Screen.J' 0 = slope by ext; simp [Screen.J',slope],Screen.K,bend] using Screen.J'_deriv 0 h

theorem deriv_bend {x : ℝ} (h : 0 < x) : HasDerivAt bend (third x) x := by
  have a := hasDerivAt_id' x
  convert (((a.pow 3).const_mul 24).const_sub 42).div (a.pow 8) (by positivity) using 1
  unfold third
  norm_num
  field_simp
  ring

def mix (x y t : ℝ) := x+t*(y-x)
def kernel (x y t : ℝ) := (1-t)*bend (mix x y t)
def avg (x y : ℝ) := ∫ t in (0:ℝ)..1, kernel x y t
def primitive (x y t : ℝ) := V (mix x y t)+(1-t)*(y-x)*slope (mix x y t)

variable {x y t : ℝ}

theorem mix_le {x' y' : ℝ} (a : x ≤ x') (b : y ≤ y') (ht : t ∈ Icc (0:ℝ) 1) :
    mix x y t ≤ mix x' y' t := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left b ht.1]

@[simp] theorem mix_self (x t : ℝ) : mix x x t = x := by simp [mix]

theorem mix_pos (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < mix x y t := by
  have e := mix_le (min_le_left x y) (min_le_right x y) ht
  rw [mix_self] at e
  exact (lt_min hx hy).trans_le e

theorem mix_deriv (x y t : ℝ) : HasDerivAt (mix x y) (y-x) t := by
  simpa only [one_mul,mix] using ((hasDerivAt_id' t).mul_const (y-x)).const_add x

theorem kernel_int (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (kernel x y) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have k := (deriv_bend (mix_pos hx hy ht)).comp t (mix_deriv x y t)
  exact ((continuousAt_const.sub continuousAt_id).mul k.continuousAt).continuousWithinAt

theorem primitive_deriv (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (primitive x y) (kernel x y t*(y-x)^2) t := by
  have e := mix_pos hx hy ht
  have a := (deriv_V e).comp t (mix_deriv x y t)
  have b := (deriv_slope e).comp t (mix_deriv x y t)
  convert a.add ((((hasDerivAt_id' t).const_sub 1).mul_const (y-x)).mul b) using 1
  simp only [Function.comp_apply,kernel]
  ring

theorem avg_eq (hx : 0 < x) (hy : 0 < y) :
    avg x y*(y-x)^2 = V y-V x-slope x*(y-x) := by
  unfold avg
  rw [← intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive x y)
    (fun t ht => primitive_deriv hx hy (by simpa [uIcc_of_le zero_le_one] using ht))
    ((kernel_int hx hy).mul_const _)]
  simp [primitive,mix]
  ring

end LJ.Rigid
end
