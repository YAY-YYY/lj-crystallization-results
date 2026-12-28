import LJ.Cauchy
import LJ.Bend

/-! Coarse control of the change of squared distances and the outer-bond loss. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


structure Controlled (m : Kind) (v : Dev) : Prop where
  small : Small m v
  upos : 0 ≤ v.u
  energy : v.u ≤ 8/5*pSq m v + 9*v.r^2

def drift (s : Site) := layer s^2-flag s

def loss (m : Kind) (v : Dev) (s : Site) : ℝ :=
  if 2 ≤ R m s then
    charge (R m s) * diff m v s^2 + (8/R m s^4*drift s)*v.u
  else 0

variable {m : Kind} {v : Dev} {s : Site} {X L : ℝ}

theorem Controlled.u (a : Controlled m v) : v.u ≤ 54/100*N m v := by
  linarith only [a.energy,coarse m v,h_pos m v,a_pos m v,p_pos m v,
    sq_nonneg v.r,sq_nonneg v.t,sq_nonneg v.l]

theorem Controlled.us (a : Controlled m v) : v.u^2 ≤ 54/10000*v.u := by
  have h : v.u ≤ 54/10000 := by linarith only [a.u,show N m v ≤ 1/100 from a.small]
  rw [sq]
  exact mul_le_mul_of_nonneg_right h a.upos

theorem drift_pos (s : Site) : 0 ≤ drift s := sub_nonneg.mpr (flag_le s)
theorem drift_le (m : Kind) (s : Site) : drift s ≤ 2*R m s :=
  le_trans (sub_le_self _ (flag_range s).1) (vert_le m s)

theorem diff_sq (a : Controlled m v) (h : 2 ≤ R m s) :
    diff m v s^2 ≤ 17/10*N m v*R m s^2 := by
  have b : v.u^2 ≤ (54/10000)*(54/100)*N m v := by linarith only [a.us,a.u]
  have c := mul_le_mul (pow_le_pow_left₀ (drift_pos s) (drift_le m s) 2)
    b (sq_nonneg _) (sq_nonneg _)
  have e : diff m v s = D m v s-drift s*v.u := by unfold diff drift; ring
  rw [e]
  linarith only [sq_nonneg (D m v s+10*drift s*v.u),c,D_sq h v,
    mul_nonneg (N_pos m v) (sq_nonneg (R m s))]

theorem outer_pos (a : Controlled m v) (b : Range m X L) (h : 2 ≤ R m s) :
    8/10*R m s ≤ Q m X L s+diff m v s := by
  have t := mul_le_mul_of_nonneg_right (show N m v ≤ 1/100 from a.small) (sq_nonneg (R m s))
  have u : -(14/100)*R m s ≤ diff m v s := by
    by_contra! k
    have e := pow_lt_pow_left₀ (show 14/100*R m s < -diff m v s by linarith)
      (show 0 ≤ 14/100*R m s by linarith) (by decide : (2:ℕ) ≠ 0)
    linarith only [e,diff_sq a h,t,sq_nonneg (R m s)]
  linarith only [Q_lower b s,u]

theorem loss_pos (a : Controlled m v) (s : Site) : 0 ≤ loss m v s := by
  unfold loss
  split
  next h =>
    exact add_nonneg (mul_nonneg (charge_pos h) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by positivity) (drift_pos s)) a.upos)
  exact le_rfl

theorem loss_bound (a : Controlled m v) (s : Site) :
    loss m v s ≤ 48*N m v*reciprocal m s := by
  have p := N_pos m v
  have t := R_pos m s
  unfold loss reciprocal
  split
  next h =>
    have hp : 0 < R m s := by linarith
    have q : charge (R m s) ≤ 22/R m s^5 := by
      unfold charge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_pos hp 5]
    have d := mul_le_mul q (diff_sq a h) (sq_nonneg _) (by positivity)
    have e := mul_le_mul (mul_le_mul_of_nonneg_left (drift_le m s)
      (show 0 ≤ 8/R m s^4 by positivity)) a.u a.upos (by positivity)
    refine (add_le_add d e).trans ?_
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg p (pow_nonneg t 9)]
  positivity

end LJ.Rigid
end
