import LJ.ShortSum

/-! Short-time bounds for the two moments. The first vertical weight is enclosed by convex secants. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open MeasureTheory

def lower (b : ℝ) := (1-eps)^3*amplitude b/192
def upper (b : ℝ) := (1+eps)^3*amplitude b/192

theorem short_bounds {b : ℝ} (h : window b) :
    lower b ≤ short 0 b ∧ short 0 b ≤ upper b := by
  have e (c : ℝ) : ∫ t in Ioc (0:ℝ) T, (c*amplitude b/2)*√t = c*amplitude b/192 := by
    rw [integral_const_mul,sqrt_int];ring
  have g (c : ℝ) : IntegrableOn (fun t => (c*amplitude b/2)*√t) (Ioc 0 T) :=
    (by fun_prop : Continuous (fun t => (c*amplitude b/2)*√t)).integrableOn_Ioc
  rw [lower,upper,← e,← e ((1+eps)^3),front_eq h.pos]
  constructor
  · refine setIntegral_mono_on (g _) (front_int h.pos) measurableSet_Ioc ?_
    intro t ht
    unfold front
    linarith only [(trace_bounds h ht.1 ht.2).1]
  refine setIntegral_mono_on (front_int h.pos) (g _) measurableSet_Ioc ?_
  intro t ht
  unfold front
  linarith only [(trace_bounds h ht.1 ht.2).2]

theorem tangent (b d : ℝ) (s : Site) (t : ℝ) :
    density 0 b s t - 3*(d-b)*density 1 b s t ≤ density 0 d s t := by
  have h := Real.add_one_le_exp (-(d-b)*vert s*t)
  have e := mul_le_mul_of_nonneg_left h
    (show 0 ≤ t^2*exp (-(q b s*t)) by positivity)
  rw [mul_assoc (t^2) (exp _ : ℝ) (exp _),← exp_add,
    show -(q b s*t)+ -(d-b)*vert s*t = -(q d s*t) by unfold q;ring] at e
  norm_num [density,heat,Nat.factorial]
  linarith only [e]

theorem tangent_sum {b d : ℝ} (a : 0 < b) (p : 0 < d) :
    short 0 b - 3*(d-b)*short 1 b ≤ short 0 d := by
  have h := (parts (by decide : 0 ≤ 1) a).1
  have g := (parts le_rfl a).1.mul_left (3*(d-b))
  rw [short,short,short,← tsum_mul_left,← h.tsum_sub g]
  refine (h.sub g).tsum_le_tsum ?_ (parts (by decide : 0 ≤ 1) p).1
  intro s
  simp only [Pi.sub_apply,early]
  have i (k : ℕ) (u : ℝ) : IntegrableOn (density k u s) (Ioc 0 T) :=
    (density_cont k u s).integrableOn_Ioc
  rw [← integral_const_mul,← integral_sub (i 0 b) ((i 1 b).const_mul _)]
  exact setIntegral_mono_on ((i 0 b).sub ((i 1 b).const_mul _)) (i 0 d) measurableSet_Ioc
    (fun t _ => tangent b d s t)

end LJ.Ewald
end
