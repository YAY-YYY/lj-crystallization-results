import LJ.ShortBounds

/-! Rational enclosures at a trial squared height and at the two neighbouring secant points. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


def B := (666479002488:ℝ)/10^12
def step := (1:ℝ)/10^9

theorem B_mem : window B := by norm_num [window,B]
theorem B_pos : 0 < B := B_mem.pos

theorem short_interval {b l u : ℝ} (h : window b) (p : 0 ≤ l) (r : 0 ≤ u)
    (a : l^2 * (3*b)*96^2 ≤ (1-eps)^6*(3.14159265358979323846:ℝ)^3)
    (c : (1+eps)^6*(3.14159265358979323847:ℝ)^3 ≤ u^2*(3*b)*96^2) :
    l ≤ short 0 b ∧ short 0 b ≤ u := by
  have f := h.pos
  have g := eps_nn
  have k := eps_one
  have t := pi_pos
  have l₀ : 0 ≤ 1-eps := sub_nonneg.mpr k.le
  obtain ⟨i,j⟩ := short_bounds h
  unfold lower amplitude at i
  unfold upper amplitude at j
  constructor
  · refine le_trans ?_ i
    rw [← sq_le_sq₀ p (by positivity),div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    have v := a.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 3) (by positivity))
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [v]
  refine j.trans ?_
  rw [← sq_le_sq₀ (by positivity) r,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have v := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pi_pos.le Real.pi_lt_d20.le 3)
    (show 0 ≤ (1+eps)^6 by positivity)).trans c
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [v]

theorem short_base :
    4102038318240587936/10^20 ≤ short 0 B ∧ short 0 B ≤ 4102038318240587939/10^20 := by
  apply short_interval B_mem <;> norm_num [B,eps]

theorem short_lower :
    4102038321317982953/10^20 ≤ short 0 (B-step) ∧
    short 0 (B-step) ≤ 4102038321317982956/10^20 := by
  apply short_interval <;> norm_num [window,B,eps,step]

theorem short_upper :
    4102038315163192925/10^20 ≤ short 0 (B+step) ∧
    short 0 (B+step) ≤ 4102038315163192928/10^20 := by
  apply short_interval <;> norm_num [window,B,eps,step]

theorem short_first :
    1025798335/10^11 ≤ short 1 B ∧ short 1 B ≤ 1025798341/10^11 := by
  have l := tangent_sum B_pos (by norm_num [B,step] : 0 < B-step)
  have u := tangent_sum B_pos (by norm_num [B,step] : 0 < B+step)
  obtain ⟨a,b⟩ := short_base
  have t := short_upper.2
  have r := short_lower.2
  unfold step at l u t r
  constructor <;> linarith only [l,u,a,b,t,r]

end LJ.Ewald
end
