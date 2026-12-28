import LJ.PlaneSquare
import LJ.PlaneTail
import LJ.HeatProfile

/-! Pairing opposite points on a square shell with the same horizontal displacement. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

def axis (k : Bool) (x y : ℝ) := if k then x else y

def coef (P : Plane) := P.a^2-P.c^2
def horiz (P : Plane) (x y : ℝ) := (P.a*x+P.c*y)^2+(P.b*y)^2

theorem coef_pos (P : Plane) : 0 < coef P := by
  unfold coef
  nlinarith [P.ch,P.cl,P.ap]

theorem project_lb (P : Plane) (k : Bool) (x y : ℝ) :
    coef P * (axis k x y)^2 ≤ horiz P x y := by
  cases k <;> simp only [horiz,coef,axis,if_true,if_false,Bool.false_eq_true]
  · linarith only [sq_nonneg (P.a*x+P.c*y),mul_le_mul_of_nonneg_right P.sorted (sq_nonneg y)]
  · linarith only [sq_nonneg (P.c*x+P.a*y),mul_le_mul_of_nonneg_right P.sorted (sq_nonneg y)]

theorem inv6J {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : 1/(a*x+b*y)^6 ≤ a*(1/x^6)+b*(1/y^6) := by
  have t := invJ hx hy ha hb hab
  have z := (convexOn_pow (𝕜:=ℝ) 6).2 (show 0 ≤ 1/x by positivity)
    (show 0 ≤ 1/y by positivity) ha hb hab
  simpa only [smul_eq_mul,div_pow,one_pow] using
    (pow_le_pow_left₀ (by positivity) t 6).trans z

theorem inv6shift {x y : ℝ} (hx : 0 < x) (h1 : -1 ≤ y) (h2 : y ≤ 1) :
    1/(x+1-y)^6 + 1/(x+1+y)^6 ≤ 1/x^6 + 1/(x+2)^6 := by
  have a : 0 ≤ (1+y)/2 := by linarith
  have b : 0 ≤ (1-y)/2 := by linarith
  have e := inv6J hx (by positivity : 0 < x+2) a b (by ring)
  have f := inv6J hx (by positivity : 0 < x+2) b a (by ring)
  rw [show (1+y)/2*x+(1-y)/2*(x+2) = x+1-y by ring] at e
  rw [show (1-y)/2*x+(1+y)/2*(x+2) = x+1+y by ring] at f
  linarith only [e,f]

theorem V_project {q b t : ℝ} (hb : 0 < b) (ht : 0 < t) (a : b*t^2 ≤ q) :
    -2/b^3 * (1/t^6) ≤ V q := by
  have e : 0 < b*t^2 := by positivity
  have k := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (pow_pos e 3)
    (pow_le_pow_left₀ e.le a 3)
  have he : -2/b^3 * (1/t^6) = -(2/(b*t^2)^3) := by ring
  have g : 0 ≤ 1/q^6 := by positivity
  unfold V
  linarith only [g,he,k]

theorem q0_project (P : Plane) (k : Bool) (i j : ℤ) :
    coef P * (axis k i j)^2 ≤ q0 P i j := by
  simpa only [q0,Plane.loc,horiz,add_zero] using project_lb P k i j

theorem q1_project (P : Plane) (A : Cap) (k : Bool) (i j : ℤ) :
    coef P * (axis k i j-axis k A.x A.y)^2 ≤ q1 P A A.g i j := by
  have e : axis k i j-axis k A.x A.y = axis k ((i:ℝ)-A.x) ((j:ℝ)-A.y) := by cases k <;> rfl
  rw [e]
  apply (project_lb _ _ _ _).trans
  unfold horiz q1 Plane.loc Cap.X Cap.Y
  linarith only [sq_nonneg A.g]

theorem shift_pair {b x y q r : ℝ} (hb : 0 < b) (hx : 0 < x) (h1 : -1 ≤ y) (h2 : y ≤ 1)
    (a : b*(x+1-y)^2 ≤ q) (c : b*(x+1+y)^2 ≤ r) :
    (-2/b^3)*(1/x^6+1/(x+2)^6) ≤ V q+V r := by
  have t := mul_le_mul_of_nonpos_left (inv6shift hx h1 h2) (show -2/b^3 ≤ 0 by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  rw [mul_add _ (1/(x+1-y)^6)] at t
  exact t.trans (add_le_add (V_project hb (by linarith) a) (V_project hb (by linarith) c))

theorem paired (P : Plane) (A : Cap) (r : Row) (k : Bool) {x : ℝ} (hx : 0 < x)
    (h : axis k r.1 r.2 = x+1 ∨ axis k r.1 r.2 = -(x+1)) :
    (-2/(coef P)^3)*unit x ≤ node P A A.g r + node P A A.g (-r) := by
  have hp := coef_pos P
  have z : axis k (-r).1 (-r).2 = -axis k r.1 r.2 := by cases k <;> simp [axis]
  have t0 : 0 ≤ axis k A.x A.y := by cases k <;> [exact A.y0; exact A.x0]
  have t1 : axis k A.x A.y ≤ 1 := by
    cases k <;> simp [axis] <;> linarith [A.tri,A.x0,A.y0]
  have u := q0_project P k r.1 r.2
  have v := q1_project P A k r.1 r.2
  have w := q1_project P A k (-r).1 (-r).2
  rw [z] at w
  have e : coef P*(x+1)^2 ≤ q0 P r.1 r.2 := by
    rcases h with h|h <;> simpa only [h,neg_sq] using u
  have t : (-2/coef P^3)*(1/x^6+1/(x+2)^6) ≤
      V (q1 P A A.g r.1 r.2)+V (q1 P A A.g (-r).1 (-r).2) := by
    rcases h with h|h
    · rw [h] at v w
      refine shift_pair hp hx (by linarith) t1 v ?_
      linarith only [w]
    · rw [h,neg_neg] at w
      rw [h] at v
      rw [add_comm (V _)]
      refine shift_pair hp hx (by linarith) t1 w ?_
      linarith only [v]
  unfold node unit
  rw [q0_neg]
  simp only [div_eq_mul_inv] at t ⊢
  have qq := V_project hp (by positivity) e
  simp only [div_eq_mul_inv] at qq
  linarith only [t,qq]

end LJ.Screen
end
