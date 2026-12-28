import LJ.Orthogonal

/-! Uniform short-time trace bounds with a rational relative error. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open Finset

def window (b : ℝ) := 66/100 ≤ b ∧ b ≤ 67/100
def amplitude (b : ℝ) := 2*√(π^3/(3*b))
def standard (b t : ℝ) := √(π/t)*(√(π/(3*t))*√(π/(4*b*t)))

variable {b t : ℝ}

theorem window.pos (h : window b) : 0 < b := by linarith [h.1]
theorem amp_pos (a : 0 < b) : 0 < amplitude b := by unfold amplitude; positivity

theorem standard_eq (a : 0 < b) (p : 0 < t) :
    4*t^2*standard b t = amplitude b*√t := by
  have u := Real.pi_pos
  unfold standard amplitude
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ π/t),
    Real.sq_sqrt (by positivity : 0 ≤ π/(3*t)), Real.sq_sqrt (by positivity : 0 ≤ π/(4*b*t)),
    Real.sq_sqrt (by positivity : 0 ≤ π^3/(3*b)), Real.sq_sqrt p.le]
  field_simp
  ring

theorem piece_bounds (h : window b) (p : 0 < t) (u : t ≤ T) (l : Label) :
    (1-eps)^3*standard b t ≤ piece b t l ∧ piece b t l ≤ (1+eps)^3*standard b t := by
  have f := eps_nn
  have g := h.pos
  unfold T at u
  have r₁' := row_bounds p (by linarith) (r₁ l)
  have r₂' := row_bounds (show 0 < 3*t by positivity) (by linarith) (r₂ l)
  have r₃' := row_bounds (show 0 < 4*b*t by positivity)
    (by nlinarith only [p,u,mul_le_mul_of_nonneg_right h.2 p.le]) (r₃ l)
  have nn (v x : ℝ) : 0 ≤ row v x := tsum_nonneg fun _ => (exp_pos _).le
  have a : 0 ≤ 1-eps := sub_nonneg.mpr eps_one.le
  constructor
  · have w := mul_le_mul r₁'.1 (mul_le_mul r₂'.1 r₃'.1 (by positivity) (nn _ _))
      (by positivity) (nn _ _)
    exact le_trans (le_of_eq (by unfold standard;ring)) w
  have w := mul_le_mul r₁'.2 (mul_le_mul r₂'.2 r₃'.2 (nn _ _) (by positivity))
    (mul_nonneg (nn _ _) (nn _ _)) (by positivity)
  exact w.trans_eq (by unfold standard;ring)

theorem trace_bounds (h : window b) (p : 0 < t) (u : t ≤ T) :
    (1-eps)^3*amplitude b*√t ≤ t^2*trace b t ∧ t^2*trace b t ≤ (1+eps)^3*amplitude b*√t := by
  have e : (Fintype.card Label:ℝ) = 4 := by norm_num [Label]
  have l := sum_le_sum (s := univ) (fun i _ => (piece_bounds h p u i).1)
  have r := sum_le_sum (s := univ) (fun i _ => (piece_bounds h p u i).2)
  rw [sum_const,card_univ,nsmul_eq_mul,e,← trace_eq h.pos p] at l r
  rw [mul_assoc ( _ ^ 3),mul_assoc ( (1+eps)^3),← standard_eq h.pos p]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg t),
    mul_le_mul_of_nonneg_left r (sq_nonneg t)]

end LJ.Ewald
end
