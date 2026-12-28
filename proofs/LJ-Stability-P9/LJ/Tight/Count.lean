import LJ.Tight.Reduce

/-! Volume count for a separated sample. The integration constant cancels. -/
noncomputable section
namespace LJ.Stability.Bond.Refined
open Finset Filter
open scoped Classical RealInnerProductSpace

open MeasureTheory Metric

theorem volume_real_ball (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r^3 * volume.real (ball (0:E) 1) := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume x hr,finrank_euclideanSpace,
    Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),measureReal_def]

theorem ball_count {X : Finset E} (hs : Sep d X) {R : ℝ} (hr : 7 ≤ R)
    (hx : ∀ x ∈ X, ‖x‖ ≤ R) : (X.card:ℝ) ≤ 22*R^3 := by
  let a : ℝ := 0.3815
  have ha : 0 < a := by norm_num [a]
  have hrp : 0 < R := by linarith
  have hu : (↑X : Set E).PairwiseDisjoint (fun x => ball x a) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm,show a+a=d by norm_num [a,d]]
    exact hs x hx y hy hxy
  have hsub : (⋃ x ∈ X, ball x a) ⊆ ball (0:E) (R+a) := by
    intro z hz
    obtain ⟨x,hxz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hxm,hh⟩ := Set.mem_iUnion.mp hxz
    rw [mem_ball,dist_zero_right]
    rw [mem_ball,dist_eq_norm] at hh
    linarith [norm_sub_norm_le z x,hx x hxm]
  have hv : 0 < volume.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  have h := measureReal_mono (μ:=volume) hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hu (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),volume_real_ball _ (add_pos hrp ha)] at h
  simp only [volume_real_ball _ ha,sum_const,nsmul_eq_mul,← mul_assoc] at h
  have h1 : (X.card:ℝ)*a^3 ≤ (R+a)^3 := (mul_le_mul_iff_of_pos_right hv).mp h
  have h2 : (R+a)^3 ≤ (1.06*R)^3 :=
    pow_le_pow_left₀ (by positivity) (by unfold a;linarith) _
  apply (mul_le_mul_iff_of_pos_right (pow_pos ha 3)).mp
  refine h1.trans (h2.trans ?_)
  rw [mul_pow, mul_right_comm (22:ℝ)]
  exact mul_le_mul_of_nonneg_right (by norm_num [a]) (by positivity)

end LJ.Stability.Bond.Refined
end
