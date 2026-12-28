import LJ.Edge.GainAverage
import LJ.Edge.GainSeven

/-! The geometric gain in the edge budget, via the seven certified phases. -/
noncomputable section
namespace LJ.Edge

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

namespace Gain

theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  rw [avg,intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    inv_mul_cancel_left₀ (by positivity)]

theorem avg_deficit (X : Finset E) (a b : ℝ) (x y : E) :
    avg (fun θ => deficit X (observer a b x y θ)) =
      1 - ∑ z ∈ X, avg (signal a b x y z) := by
  have hc : Continuous (fun θ => ∑ z ∈ X, signal a b x y z θ) :=
    continuous_finset_sum X (fun z _ => signal_cont a b x y z)
  change (2*π)⁻¹ * (∫ θ in (0:ℝ)..2*π, 1 - ∑ z ∈ X, signal a b x y z θ) = _
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum (fun z _ => (signal_cont a b x y z).intervalIntegrable _ _),
    mul_sub]
  unfold avg
  rw [← mul_sum]
  exact congrArg (fun c => c - _) (avg_const 1)

theorem Certified.circle {rs : List Row} {n m N B : ℕ} (ht : Certified rs n m N B)
    {X : Finset E} (hs : Sep d X) {x y : E} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) (a b : ℝ) (hb : (m:ℝ)/n * D ≤ 4*b^2) :
    (∑ z ∈ (X.erase x).erase y, P a b ‖x-y‖ ‖x-z‖ ‖y-z‖) ≤
      cost a b ‖x-y‖ - B/N := by
  have hm := ht.mean hs (observer_orbit a b x y) hb
  have hi : y ∈ X.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  rw [avg_deficit,← sum_erase_add X _ hx,← sum_erase_add (X.erase x) _ hi,
    funext (signal_start a b x y),funext (signal_finish a b x y),avg_const,avg_const] at hm
  have he : (∑ z ∈ (X.erase x).erase y, P a b ‖x-y‖ ‖x-z‖ ‖y-z‖) =
      ∑ z ∈ (X.erase x).erase y, avg (signal a b x y z) :=
    sum_congr rfl (fun z _ => (signal_mean a b hxy z).symm)
  rw [he,cost]
  linarith only [hm]

theorem Certified.price_bound {rs : List Row} {n m N B : ℕ} (ht : Certified rs n m N B)
    {X : Finset E} (hs : Sep d X) {x y : E} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) (a b : ℝ) (hb : (m:ℝ)/n * D ≤ 4*b^2) :
    (∑ z ∈ (X.erase x).erase y, price a b ‖x-y‖ ‖x-z‖ ‖y-z‖) ≤
      cost a b ‖x-y‖ - B/N := by
  have h₁ := ht.circle hs hx hy hxy a b hb
  have h₂ := ht.circle hs hy hx hxy.symm a b hb
  rw [norm_sub_rev y x,erase_right_comm] at h₂
  unfold price
  rw [← sum_div,sum_add_distrib]
  linarith only [h₁,h₂]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem seven_margin : Certified seven 10000 1225 999995 16049 := by
  apply checkTable_sound
  decide +kernel

end Gain

variable {X : Finset E} {x y : E}

/-- Keeping the exact extremal column sums of the same seven-row table. -/
theorem price_bound_gain_strong (hs : Sep d X)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (a b : ℝ)
    (hb : 0.1225*(d^2/2) ≤ 4*b^2) :
    (∑ z ∈ (X.erase x).erase y, price a b ‖x-y‖ ‖x-z‖ ‖y-z‖) ≤
      cost a b ‖x-y‖ - 16049/999995 := by
  have hh : (↑(1225:ℕ):ℝ)/↑(10000:ℕ) * Gain.D ≤ 4*b^2 := by
    norm_num [Gain.D] at hb ⊢
    linarith only [hb]
  have hp := Gain.seven_margin.price_bound hs hx hy hxy a b hh
  push_cast at hp
  exact hp

/-- The gain and threshold of the seven-phase certificate. -/
theorem price_bound_gain (hs : Sep d X)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (a b : ℝ)
    (hb : 0.14*(d^2/2) ≤ 4*b^2) :
    (∑ z ∈ (X.erase x).erase y, price a b ‖x-y‖ ‖x-z‖ ‖y-z‖) ≤
      cost a b ‖x-y‖ - 0.01604 := by
  have hh : (↑(1225:ℕ):ℝ)/↑(10000:ℕ) * Gain.D ≤ 4*b^2 := by
    norm_num [Gain.D] at hb ⊢
    linarith only [hb,sq_nonneg d]
  have hp := Gain.seven_ok.price_bound hs hx hy hxy a b hh
  push_cast at hp
  linarith only [hp]

theorem cost_gain_nonneg (a b : ℝ) {r : ℝ} (hr : d ≤ r)
    (hb : 0.14*(d^2/2) ≤ 4*b^2) : 0 ≤ cost a b r - 0.01604 := by
  let y := r • LJ.Angular.axis 0
  have hp := d_pos.trans_le hr
  have he : ‖(0:E)-y‖ = r := by
    rw [zero_sub,norm_neg,show y = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    simp [LJ.Angular.axis]
  have hne : (0:E) ≠ y := norm_sub_pos_iff.mp (he.symm ▸ hp)
  have hs : Sep d ({0,y} : Finset E) := by
    intro z hz w hw hn
    simp only [mem_insert,mem_singleton] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
    · exact (hn rfl).elim
    · exact he.symm ▸ hr
    · rw [norm_sub_rev,he]; exact hr
    · exact (hn rfl).elim
  have ht := price_bound_gain hs (by simp) (by simp) hne a b hb
  rw [he] at ht
  exact (sum_nonneg (fun _ _ => price_nonneg _ _ _ _ _)).trans ht

end LJ.Edge
end
