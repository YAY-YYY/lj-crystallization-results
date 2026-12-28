import LJ.ProjectBox

/-! Enclosing the projection error and substituting both affine minorants. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

variable {B : Box} {v : R6} {h u w : ℝ}

theorem Inside.disc_bound (i : Inside B v) (s t : Lin) :
    disc v.x v.y v.d (s.atV v) (t.atV v) ≤
      ↑(loss B.r.x B.r.y (-(B.r.d:ℤ)) (s.size B) (t.size B)) := by
  rw [loss_cast]
  push_cast
  have u := i.size s
  have w := i.size t
  have x0 : 0 ≤ v.x := le_trans (by positivity) i.x.1
  have y0 : 0 ≤ v.y := le_trans (by positivity) i.y.1
  have d0 : 0 ≤ v.d := le_trans (by positivity) i.d.1
  unfold disc
  rw [neg_mul,neg_mul,sub_neg_eq_add,sub_eq_add_neg]
  apply add_le_add
  · rw [← sq_abs (s.atV v),← sq_abs (t.atV v)]
    have := i.x.2
    have := i.y.2
    gcongr
  · refine le_trans (neg_le_abs _) ?_
    rw [abs_mul,abs_mul,abs_of_nonneg d0]
    exact mul_le_mul (mul_le_mul i.d.2 u (abs_nonneg _) (by positivity)) w
      (abs_nonneg _) (mul_nonneg (by positivity) ((abs_nonneg _).trans u))

theorem Inside.height_support (i : Inside B v) (a : Valid v h u w)
    (hd : 0 < d4 B.l B.r) (p : Plan) : (hPlane B p).atV v ≤ (G:ℝ)^2*h := by
  let s := errX p.u p.v
  let t := errY p.u p.v
  have hx := a.signs.1
  have ep := disc_nonneg hx a.area_pos.le (s.atV v) (t.atV v)
  have b := i.disc_bound s t
  have hd' : 0 < (d4 B.l B.r:ℝ) := by exact_mod_cast hd
  have e := div_le_div₀ (ep.trans b) b hd' i.area.1
  have j : (trial p.u p.v).atV v-(G:ℝ)^2*h ≤
      disc v.x v.y v.d (s.atV v) (t.atV v)/area4 v := by
    rw [le_div_iff₀ a.area_pos,mul_comm]
    exact (a.error p).le
  rw [hPlane,Lin.at_shift]
  have k : (correction B p.u p.v:ℝ) ≤
      -↑(loss B.r.x B.r.y (-(B.r.d:ℤ)) (s.size B) (t.size B))/(d4 B.l B.r:ℝ) := by
    rw [← Int.cast_neg]
    exact div_le _ _ hd'
  rw [neg_div] at k
  linarith only [k,j.trans e]

def planeVal (p : Plan) (t k : ℕ) (h d : ℝ) :=
  (p.b:ℝ)*G+(t:ℝ)*(p.hc-h)+(k:ℝ)*(p.dc-d)

theorem major_eq (p : Plan) (t k h d : ℕ) :
    (major p t k h d:ℝ) = planeVal p t k h d := by
  unfold major planeVal
  push_cast
  rfl

theorem Inside.far_support (i : Inside B v) (a : Valid v h u w) (hd : 0 < d4 B.l B.r)
    (p : Plan) (t k : ℕ) :
    (farLine B p t k).atV v ≤ -16*(G:ℝ)^2*planeVal p t k h (LJ.Screen.delta v) := by
  rw [farLine,Lin.at_shift,Lin.at_plus,Lin.at_times,Lin.at_times]
  push_cast
  have hd' : 4*area4 v = 16*(G:ℝ)*LJ.Screen.delta v := by
    unfold LJ.Screen.delta
    have hg := gp
    field_simp
    ring
  have z := i.plane.trans hd'.le
  unfold planeVal
  linarith only [mul_le_mul_of_nonneg_left (i.height_support a hd p) (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left z (mul_nonneg gp.le (Nat.cast_nonneg (α:=ℝ) k))]

end LJ.Screen
end
