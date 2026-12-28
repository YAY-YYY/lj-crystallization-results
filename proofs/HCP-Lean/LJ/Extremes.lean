import LJ.Axial

/-! Exclude the two noncompact ends of the HCP parameter interval. -/
noncomputable section
namespace LJ
open Finset

theorem M6_plane {x : ℝ} (hx : 0 < x) : 6 ≤ M 6 0 x := by
  let s : Finset Site := {(false,1,0,0),(false,-1,0,0),(false,0,1,0),
    (false,0,-1,0),(false,1,-1,0),(false,-1,1,0)}
  have h := (weight_sum (j := 6) (by decide) 0 hx).sum_le_tsum s
    (fun i _ => weight_nn _ _ hx i)
  refine le_trans ?_ h
  have hw : ∀ i ∈ s, weight 6 0 x i = 1 := by
    intro i hi
    simp only [s, mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [weight, q, horiz, rowX, rowY, flag, vert, layer]
  rw [sum_congr rfl hw, sum_const, show s.card = 6 by decide]
  norm_num

theorem M6_axis {x : ℝ} (hx : 0 < x) : 2/(4*x)^6 ≤ M 6 0 x := by
  let s : Finset Site := {(false,0,0,1),(false,0,0,-1)}
  have h := (weight_sum (j := 6) (by decide) 0 hx).sum_le_tsum s
    (fun i _ => weight_nn _ _ hx i)
  refine le_trans ?_ h
  norm_num [s, weight, q, horiz, rowX, rowY, flag, vert, layer]
  ring_nf
  exact le_rfl

theorem M3_compare {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : x^3*M 3 0 x ≤ y^3*M 3 0 y := by
  have hy := hx.trans_le h
  unfold M
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply ((weight_sum (j := 3) le_rfl 0 hx).mul_left _).tsum_le_tsum _ <|
    (weight_sum (j := 3) le_rfl 0 hy).mul_left _
  intro s
  by_cases e : s = origin
  · subst s; simp [weight_origin (by decide : 0 < 3)]
  have hq : x*q y s ≤ y*q x s := by
    unfold q
    nlinarith only [mul_le_mul_of_nonneg_right h (horiz_nn s)]
  have he := pow_le_pow_left₀ (mul_nonneg hx.le (q_nn _ hy.le)) hq 3
  rw [mul_pow, mul_pow] at he
  simp only [weight, pow_zero, add_zero, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ (pow_pos (q_pos hx e) _) (pow_pos (q_pos hy e) _)]
  exact he

theorem left_end {x l T : ℝ} (hx : 0 < x) (hl : x ≤ l) (hT : 0 < T)
    (small : (4*l)^6*M 3 0 l ^ 2 < 4*T) : -T < axial x := by
  have h := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hx.le 3) (M_nn 3 0 hx)) (M3_compare hx hl) 2
  have e : (4*x)^6 * M 3 0 x ^ 2 < 4*T := by
    nlinarith only [small, h]
  rw [axial_gt_iff hx]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (M6_axis hx) (by positivity))
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith

theorem right_end {x r T : ℝ} (hr : 0 < r) (hx : r ≤ x) (hT : 0 < T)
    (large : M 3 0 r ^ 2 < 12*T) : -T < axial x := by
  have hp := hr.trans_le hx
  rw [axial_gt_iff hp]
  exact (pow_le_pow_left₀ (M_nn _ _ hp) (M_anti le_rfl 0 hr hx) 2).trans_lt
    (large.trans_le (by nlinarith [M6_plane hp]))

end LJ
end
