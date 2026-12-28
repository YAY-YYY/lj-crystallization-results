import LJ.SepCount
import LJ.SepTail

/-! Each ordered trial edge is counted by its initial and terminal points.
Both counts may include the center itself. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

open MeasureTheory Metric

def volumeRatio (r : ℝ) := ((r+0.381)/0.381)^3
def inBall (c : E) (r : ℝ) (x : E) := if ‖x-c‖ ≤ r then (1:ℝ) else 0

theorem inBall_nn (c : E) (r : ℝ) (x : E) : 0 ≤ inBall c r x := by
  unfold inBall
  split <;> norm_num

theorem packing {X : Finset E} (hs : Sep d X) {R : ℝ} (hr : 0 ≤ R) (c : E)
    (hx : ∀ x ∈ X, ‖x-c‖ ≤ R) : (X.card:ℝ) ≤ volumeRatio R := by
  let a : ℝ := 0.381
  have ha : 0 < a := by norm_num [a]
  have hu : (↑X : Set E).PairwiseDisjoint (fun x => ball x a) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm,show a+a=d by norm_num [a,d]]
    exact hs x hx y hy hxy
  have hsub : (⋃ x ∈ X, ball x a) ⊆ ball c (R+a) := by
    intro z hz
    obtain ⟨x,hxz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hxm,hh⟩ := Set.mem_iUnion.mp hxz
    rw [mem_ball,dist_eq_norm]
    rw [mem_ball,dist_eq_norm] at hh
    have hu := dist_triangle z x c
    simp only [dist_eq_norm] at hu
    linarith only [hu,hh,hx x hxm]
  have hv : 0 < volume.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  have h := measureReal_mono (μ:=volume) hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hu (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),Bond.volume_real_ball _ (add_pos_of_nonneg_of_pos hr ha)] at h
  simp only [Bond.volume_real_ball _ ha,sum_const,nsmul_eq_mul,← mul_assoc] at h
  have h1 : (X.card:ℝ)*a^3 ≤ (R+a)^3 := (mul_le_mul_iff_of_pos_right hv).mp h
  rw [volumeRatio,div_pow,le_div_iff₀ (pow_pos ha 3)]
  exact h1

theorem sum_ball {X : Finset E} (hs : Sep d X) {R : ℝ} (hr : 0 ≤ R) (c : E) :
    ∑ x ∈ X, inBall c R x ≤ volumeRatio R := by
  rw [show (∑ x ∈ X, inBall c R x) = _ from sum_boole (fun x => ‖x-c‖ ≤ R) X]
  exact packing (Bond.sep_sub hs (filter_subset _ X)) hr c (fun _ h => (mem_filter.mp h).2)

theorem count_both {X : Finset E} (hs : Sep d X) {R L : ℝ} (hr : 0 ≤ R)
    (hl : 0 ≤ L) (c : E) :
    ∑ x ∈ X, ∑ y ∈ X, inBall c R x * inBall x L y ≤ volumeRatio R * volumeRatio L := by
  have hn : 0 ≤ volumeRatio L := by unfold volumeRatio; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_ball hs hr c) hn)
  rw [sum_mul]
  refine sum_le_sum (fun x _ => ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_ball hs hl x) (inBall_nn _ _ _)

end LJ.Double
end
