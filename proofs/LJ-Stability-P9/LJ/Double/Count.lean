import LJ.Double.Stair

/-! The counts use open balls of radius d/2 and closed center constraints.
All endpoints are included. No floor or boundary regularity is needed. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

def base : ℕ := 10^24 * 38100^6

theorem base_pos : 0 < (base:ℝ) := by norm_num [base]

def Step.test (z : Step) (o : Offer) :=
  decide ((o.b*100000)^2 + (o.a*z.L)^2 ≤ (100*z.H)^2)

def Step.num (z : Step) (h : ℕ) := z.p*(38100+h+z.H)^3*(38100+z.L)^3

def Step.charge (z : Step) (t : ℝ) := if t ≤ (z.L:ℝ)/100000 then (z.p:ℝ)/Ramp.Y else 0

theorem Step.radius {z : Step} {o : Offer} (hc : z.test o = true) :
    Real.sqrt (o.α^2*((z.L:ℝ)/100000)^2+o.β^2) ≤ z.H/100000 := by
  have he : ((o.b:ℝ)*100000)^2+(o.a*(z.L:ℝ))^2 ≤ (100*(z.H:ℝ))^2 := by
    exact_mod_cast of_decide_eq_true hc
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  unfold Offer.α Offer.β
  linarith only [he]

theorem Step.entry {z : Step} {o : Offer} (hc : z.test o = true)
    {r : ℝ} (x y c : E) :
    z.charge ‖x-y‖ * reach o.α o.β r x y c ≤
      z.p/(Ramp.Y:ℝ) * (inBall c (z.H/100000+r) x * inBall x (z.L/100000) y) := by
  unfold charge
  split
  next h =>
    have heq : inBall x (z.L/100000) y = 1 := by
      rw [inBall,norm_sub_rev y x,if_pos h]
    rw [heq,mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold reach inBall
    split
    next ha =>
      have he : Real.sqrt (o.α^2*‖x-y‖^2+o.β^2) ≤ (z.H:ℝ)/100000 := by
        refine le_trans (Real.sqrt_le_sqrt ?_) (Step.radius hc)
        exact add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg o.α)) le_rfl
      have hh : ‖x-c‖ ≤ (z.H:ℝ)/100000+r := ha.trans (add_le_add he le_rfl)
      rw [if_pos hh]
    · split <;> norm_num
  · rw [zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (inBall_nn _ _ _) (inBall_nn _ _ _))

theorem Step.estimate {X : Finset E} (hs : Sep d X) {z : Step} {o : Offer}
    (hc : z.test o = true) (h : ℕ) (c : E) :
    (∑ x ∈ X, ∑ y ∈ X, z.charge ‖x-y‖ * reach o.α o.β (h/100000) x y c)
      ≤ (z.num h:ℝ)/base := by
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ => entry (r:=(h:ℝ)/100000) hc x y c) ?_
  have hh := count_both hs (R:=(z.H:ℝ)/100000+h/100000)
    (L:=(z.L:ℝ)/100000) (by positivity) (by positivity) c
  simp only [← mul_sum] at hh ⊢
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (z.p:ℝ)/Ramp.Y)).trans_eq ?_
  unfold num base volumeRatio Ramp.Y
  push_cast
  ring

end LJ.Double
end
