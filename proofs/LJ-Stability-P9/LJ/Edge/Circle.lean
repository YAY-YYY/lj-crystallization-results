import LJ.Edge.CircleGeometry

/-! Edgewise packing by averaging a Blichfeldt weight on a normal circle. -/
noncomputable section
namespace LJ.Edge

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

theorem raw_sum {X : Finset E} (hs : Sep d X) (w : E) :
    (∑ z ∈ X, (1-2*‖z-w‖^2/d^2)) ≤ 1 := by
  by_cases he : X.Nonempty
  · have hp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
    have hh := Bond.pair_lower hs
    rw [Bond.pair_sq X w] at hh
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div,← mul_sum]
    apply sub_le_comm.mp
    rw [le_div_iff₀ (pow_pos d_pos 2)]
    apply (mul_le_mul_iff_of_pos_left hp).mp
    linarith only [hh,sq_nonneg (‖∑ z ∈ X, (z-w)‖)]
  · rw [not_nonempty_iff_eq_empty.mp he];simp

theorem wt_sum {X : Finset E} (hs : Sep d X) (w : E) :
    (∑ z ∈ X, wt (‖z-w‖^2)) ≤ 1 := by
  let Y := X.filter fun z => 0 ≤ 1-2*‖z-w‖^2/d^2
  have hsub : Y ⊆ X := filter_subset _ _
  have he : ∀ z ∈ X, z ∉ Y → wt (‖z-w‖^2) = 0 := by
    intro z hz hz'
    apply max_eq_left
    exact le_of_not_ge (fun h => hz' (mem_filter.mpr ⟨hz,h⟩))
  rw [← sum_subset hsub he]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (raw_sum (Bond.sep_sub hs hsub) w)
  intro z hz
  exact max_eq_right (mem_filter.mp hz).2

theorem signal_bound {X : Finset E} (hs : Sep d X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (a b θ : ℝ) :
    (∑ z ∈ (X.erase x).erase y, signal a b x y z θ) ≤ cost a b ‖x-y‖ := by
  have hi : y ∈ X.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  have hh : (∑ z ∈ X, signal a b x y z θ) ≤ 1 := wt_sum hs (observer a b x y θ)
  rw [← sum_erase_add X _ hx,← sum_erase_add (X.erase x) _ hi,
    signal_start,signal_finish] at hh
  rw [cost,le_sub_iff_add_le,le_sub_iff_add_le]
  exact hh

theorem sum_avg_le {X : Finset E} {f : E → ℝ → ℝ} {c : ℝ}
    (hc : ∀ z ∈ X, Continuous (f z)) (hf : ∀ θ, (∑ z ∈ X, f z θ) ≤ c) :
    (∑ z ∈ X, avg (f z)) ≤ c := by
  have hm : (∫ θ in (0:ℝ)..2*π, ∑ z ∈ X, f z θ) ≤ ∫ _θ in (0:ℝ)..2*π, c :=
    intervalIntegral.integral_mono (by positivity)
      ((continuous_finset_sum X hc).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) hf
  rw [intervalIntegral.integral_finset_sum (fun z hz => (hc z hz).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hm
  unfold avg
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

/-- Oriented edge bound. The same inequality also holds for a signed transverse radius. -/
theorem circle_bound_all {X : Finset E} (hs : Sep d X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (a b : ℝ) :
    (∑ z ∈ (X.erase x).erase y, P a b ‖x-y‖ ‖x-z‖ ‖y-z‖) ≤ cost a b ‖x-y‖ := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (sum_avg_le (f:=signal a b x y)
    (fun z _ => signal_cont a b x y z) (signal_bound hs hx hy hxy a b))
  exact fun z _ => (signal_mean a b hxy z).symm

theorem circle_bound {X : Finset E} (hs : Sep d X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (a : ℝ) {b : ℝ} (_hb : 0 ≤ b) :
    (∑ z ∈ (X.erase x).erase y, P a b ‖x-y‖ ‖x-z‖ ‖y-z‖) ≤ cost a b ‖x-y‖ :=
  circle_bound_all hs hx hy hxy a b

/-- The symmetrized price is covered by the same two-endpoint budget. -/
theorem price_bound {X : Finset E} (hs : Sep d X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (a b : ℝ) :
    (∑ z ∈ (X.erase x).erase y, price a b ‖x-y‖ ‖x-z‖ ‖y-z‖) ≤ cost a b ‖x-y‖ := by
  have h₁ := circle_bound_all hs hx hy hxy a b
  have h₂ := circle_bound_all hs hy hx hxy.symm a b
  rw [norm_sub_rev y x,erase_right_comm] at h₂
  unfold price
  rw [← sum_div,sum_add_distrib]
  linarith only [h₁,h₂]

theorem cost_nonneg (a b : ℝ) {r : ℝ} (hr : d ≤ r) : 0 ≤ cost a b r := by
  have hu (u : ℝ) : 1-2*(u^2*r^2+b^2)/d^2 ≤ 1 :=
    sub_le_self _ (by positivity)
  have hv : 1-2*(a^2*r^2+b^2)/d^2 + (1-2*((1-a)^2*r^2+b^2)/d^2) ≤ 1 := by
    have hq : d^2 ≤ r^2 := pow_le_pow_left₀ d_pos.le hr 2
    have hd := d_pos
    field_simp
    rw [div_le_one (pow_pos hd 2)]
    linarith only [hq,sq_nonneg ((2*a-1)*r),sq_nonneg b]
  unfold cost endpoint
  rw [sub_nonneg,max_le_iff]
  constructor
  · exact sub_nonneg.mpr (max_le (by norm_num) (hu a))
  · rw [le_sub_comm]
    exact max_le (sub_nonneg.mpr (hu _)) (le_sub_iff_add_le.mpr hv)

end LJ.Edge
end
