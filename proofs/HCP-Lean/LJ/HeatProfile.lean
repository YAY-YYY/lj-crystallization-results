import LJ.Inside

/-! Reusing the physical-height bounds after passing to squared height and area. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

open Theta
def shape (m : ℕ) := if m = 0 then rough else fine (m/10000)
def tailC (m : ℕ) : ℝ := if m = 0 then 1021/1000 else 1
def temp (m : ℕ) (h : ℝ) :=
  shape m (2*√(h/G)) + tailC m*cTail/(h/G)^2
def bill (m : ℕ) (h d : ℝ) := π*temp m h/√(d/G)

variable {P : Plane} {f : ℝ → ℝ} {c : ℝ} {m : ℕ}

theorem rule_pos (a : Rule P f c) {z : ℝ} (hz : 0 < z) : 0 ≤ f z := by
  have e := a.valid 0 0 z hz ∅
  simp at e
  have t := div_pos pi_pos P.area_pos
  nlinarith

theorem rule_anti (a : Rule P f c) {x y : ℝ} (hx : heightMin ≤ x) (h : x ≤ y) :
    f y ≤ f x := by
  rcases h.eq_or_lt with e|xy
  · rw [e]
  by_contra! hbad
  let k := (f y-f x)/(y-x)
  have kp : 0 < k := div_pos (sub_pos.mpr hbad) (sub_pos.mpr xy)
  let z := y+2+c/k
  have z1 : y+2 ≤ z := le_add_of_nonneg_right (div_nonneg a.positive kp.le)
  have yp : 0 < y := by unfold heightMin at hx; linarith
  have rz : f z ≤ c :=
    (a.tail z (le_trans (by linarith only [yp]) z1)).trans (div_le_self a.positive (one_le_pow₀ (le_trans (by linarith only [yp]) z1)))
  have b := a.convex.slope_mono_adjacent (show x ∈ Ici heightMin from hx)
    (show z ∈ Ici heightMin from by rw [mem_Ici]; linarith) xy (by linarith : y < z)
  have e : k*(z-y) ≤ f z-f y := (le_div_iff₀ (by linarith : 0 < z-y)).mp b
  have zz : k*(z-y) = 2*k+c := by unfold z; field_simp; ring
  linarith only [e,zz,rz,kp,rule_pos a yp]

theorem temp_pos (a : Rule P (shape m) (tailC m)) {h : ℝ} (hh : 0 < h) :
    0 ≤ temp m h := by
  have := gp
  exact add_nonneg (rule_pos a (by positivity))
    (div_nonneg (mul_nonneg a.positive (by norm_num [cTail])) (by positivity))

theorem rootJ {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : a*√x+b*√y ≤ √(a*x+b*y) := by
  apply le_sqrt_of_sq_le
  have c := (convexOn_pow (𝕜:=ℝ) 2).2 (sqrt_nonneg x) (sqrt_nonneg y) ha hb hab
  simpa only [smul_eq_mul,sq_sqrt hx,sq_sqrt hy] using c

theorem invJ {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : 1/(a*x+b*y) ≤ a*(1/x)+b*(1/y) := by
  have e : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with h|h
    · have : b=1 := by linarith
      simp [← h,this,hy]
    · positivity
  apply (div_le_iff₀ e).mpr
  have t : (a*(1/x)+b*(1/y))*(a*x+b*y) = (a+b)^2 + a*b*(x-y)^2/(x*y) := by
    field_simp
    ring
  rw [t,hab,one_pow]
  exact le_add_of_nonneg_right (by positivity)

theorem sqJ {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : 1/(a*x+b*y)^2 ≤ a*(1/x^2)+b*(1/y^2) := by
  have t := invJ hx hy ha hb hab
  have z := (convexOn_pow (𝕜:=ℝ) 2).2 (show 0 ≤ 1/x by positivity)
    (show 0 ≤ 1/y by positivity) ha hb hab
  simpa only [smul_eq_mul,div_pow,one_pow] using
    (pow_le_pow_left₀ (by positivity) t 2).trans z

theorem sqrtJ {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : 1/√(a*x+b*y) ≤ a*(1/√x)+b*(1/√y) := by
  have t := rootJ hx.le hy.le ha hb hab
  have px := sqrt_pos.2 hx
  have py := sqrt_pos.2 hy
  have e : 0 < a*√x+b*√y := by
    rcases ha.eq_or_lt with h|h
    · have : b=1 := by linarith
      simp [← h,this,py,hy]
    · positivity
  exact (div_le_div_of_nonneg_left zero_le_one e t).trans (invJ px py ha hb hab)

end LJ.Screen
end
