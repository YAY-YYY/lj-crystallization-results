import LJ.Double.Average

/-! A regular polygon gives a uniform upper bound for occupancy of an
arbitrary translated ball by points on the observer circle. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

open Real

structure Spacing (b h : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  br : 0 ≤ b
  hr : 0 ≤ h
  gap : h < b * sin (π/n)

def phase (n i : ℕ) := 2*(π/n)*i

namespace Spacing

variable {b h : ℝ} {n i j : ℕ}

theorem sine (H : Spacing b h n) (hi : i < j) (hj : j < n) :
    sin (π/n) ≤ sin (π/n*((j:ℝ)-i)) := by
  let u := π/(n:ℝ)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr H.pos
  have hu : 0 < u := div_pos pi_pos hn
  have he : u * (n:ℝ) = π := div_mul_cancel₀ _ hn.ne'
  have hlo : 1 ≤ (j:ℝ)-i := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hi
  have hhi : (j:ℝ)-i+1 ≤ n := by
    have hk : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    linarith only [hk,Nat.cast_nonneg (α:=ℝ) i]
  have hx : u ≤ u*((j:ℝ)-i) := le_mul_of_one_le_right hu.le hlo
  have hy : u ≤ π-u*((j:ℝ)-i) := by
    linarith only [he,mul_le_mul_of_nonneg_left hhi hu.le]
  have hb : -(π/2) ≤ u := by linarith only [pi_pos,hu]
  change sin u ≤ sin (u*((j:ℝ)-i))
  rcases le_total (u*((j:ℝ)-i)) (π/2) with hh|hh
  · exact sin_le_sin_of_le_of_le_pi_div_two hb hh hx
  rw [← sin_pi_sub (u*((j:ℝ)-i))]
  exact sin_le_sin_of_le_of_le_pi_div_two hb (by linarith only [hh]) hy

theorem chord (H : Spacing b h n) (hi : i < j) (hj : j < n)
    (a θ : ℝ) (x y : E) :
    2*h < ‖observer a b x y (θ+phase n i) - observer a b x y (θ+phase n j)‖ := by
  let t := π/n*((j:ℝ)-i)
  have hg : 2*h < 2*b*sin t := by
    have hp := H.gap.trans_le (mul_le_mul_of_nonneg_left (H.sine hi hj) H.br)
    unfold t
    linarith only [hp]
  have he : θ+phase n j = θ+phase n i+2*t := by unfold t phase;ring
  rw [he]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [observer_chord,cos_two_mul']
  have hb : 0 ≤ 2*h := mul_nonneg (by norm_num) H.hr
  have hu := pow_lt_pow_left₀ hg hb (by decide : 2 ≠ 0)
  linarith only [hu,congrArg (fun u => 2*b^2*u) (sin_sq_add_cos_sq t)]

theorem sparse (H : Spacing b h n) (a θ : ℝ) (x y m : E) :
    (∑ i ∈ range n, hit (observer a b x y (θ+phase n i)) m h) ≤ 1 := by
  let v (i : ℕ) := observer a b x y (θ+phase n i)
  have one (i j : ℕ) (hi : i < n) (hj : j < n)
      (h1 : ‖v i-m‖ ≤ h) (h2 : ‖v j-m‖ ≤ h) : i = j := by
    have hu : ‖v i-v j‖ ≤ 2*h := by
      have ht := dist_triangle_right (v i) (v j) m
      simp only [dist_eq_norm] at ht
      linarith
    rcases lt_trichotomy i j with hl|hl|hl
    · exact False.elim (not_le_of_gt (H.chord hl hj a θ x y) hu)
    · exact hl
    · rw [norm_sub_rev] at hu
      exact False.elim (not_le_of_gt (H.chord hl hi a θ x y) hu)
  change (∑ i ∈ range n, hit (v i) m h) ≤ 1
  by_cases ha : ∃ i ∈ range n, ‖v i-m‖ ≤ h
  · obtain ⟨i,hi,hv⟩ := ha
    rw [sum_eq_single_of_mem i hi]
    · exact (if_pos hv).le
    · intro j hj hn
      exact if_neg (fun hj' => hn (one j i (mem_range.mp hj) (mem_range.mp hi) hj' hv))
  · rw [sum_eq_zero]
    · exact zero_le_one
    intro j hj
    exact if_neg (fun hv => ha ⟨j,hj,hv⟩)

end Spacing

end LJ.Double
end
