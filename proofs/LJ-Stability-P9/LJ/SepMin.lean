import LJ.Cyclic

/-! A penalized minimizer at fixed cardinality. Collision truncation is exact on the
strictly negative sublevel, irrespective of the number of particles. -/
noncomputable section
namespace LJ.Stability.Bond
open Finset Filter
open scoped Classical

def trap (ε : ℝ) (X : Finset E) : ℝ := energy X + ε * ∑ x ∈ X, ‖x‖^2

theorem energy_le_trap {ε : ℝ} (he : 0 ≤ ε) (X : Finset E) :
    energy X ≤ trap ε X :=
  le_add_of_nonneg_right (mul_nonneg he (sum_nonneg fun _ _ => sq_nonneg _))

variable {ι : Type} [Fintype ι]

def gap (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)
theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity
theorem gap_lt (n : ℕ) : gap n < 1 := by
  unfold gap
  rw [div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

def wall (n : ℕ) (r : ℝ) : ℝ := (1 / (max (gap n) r)^6 - 1)^2

theorem wall_large {n : ℕ} {r : ℝ} (h : r ≤ gap n) :
    (n:ℝ)^2 ≤ wall n r := by
  unfold wall
  rw [max_eq_left h,gap,one_div_pow,one_div_one_div]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
  have he : (n:ℝ) + 2 ≤ ((n:ℝ)+2)^6 := by
    exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide)
  linarith

theorem wall_exact {n : ℕ} {r : ℝ} (h : gap n ≤ r) :
    wall n r = V r + 1 := by
  have hp := lt_of_lt_of_le (gap_pos n) h
  rw [wall, max_eq_right h, V]
  field_simp
  ring

theorem wall_le {n : ℕ} {r : ℝ} (hr : 0 < r) : wall n r ≤ V r + 1 := by
  rcases le_total (gap n) r with h|h
  · exact (wall_exact h).le
  have eh : (1/r^6-1)^2 = V r + 1 := by rw [V]; field_simp; ring
  rw [← eh,wall,max_eq_left h]
  have h6 := pow_le_one₀ (gap_pos n).le (gap_lt n).le (n:=6)
  have h6p := pow_pos (gap_pos n) 6
  exact pow_le_pow_left₀ (sub_nonneg.mpr ((one_le_div h6p).mpr h6))
    (sub_le_sub_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le h 6)) _) 2

def entry (f : ι → E) (i j : ι) : ℝ :=
  if i = j then 1 else wall (Fintype.card ι) ‖f i - f j‖

def trial (ε : ℝ) (f : ι → E) : ℝ :=
  ((∑ i, ∑ j, entry f i j) - (Fintype.card ι:ℝ)^2)/2 + ε * ∑ i, ‖f i‖^2

theorem entry_nonneg (f : ι → E) (i j : ι) : 0 ≤ entry f i j := by
  unfold entry wall
  split <;> positivity

theorem continuous_trial (ε : ℝ) : Continuous (trial (ι:=ι) ε) := by
  unfold trial
  refine Continuous.add ((Continuous.sub (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => ?_) continuous_const).div_const _) ?_
  · by_cases h : i = j
    · simp only [entry, if_pos h]; exact continuous_const
    simp only [entry, if_neg h, wall]
    have hp (f : ι → E) : 0 < max (gap (Fintype.card ι)) ‖f i - f j‖ :=
      lt_of_lt_of_le (gap_pos _) (le_max_left _ _)
    exact ((continuous_const.div (Continuous.pow (by fun_prop) 6)
      (fun f => (pow_pos (hp f) 6).ne')).sub continuous_const).pow 2
  · fun_prop

theorem trial_tends {ε : ℝ} (he : 0 < ε) :
    Tendsto (trial (ι:=ι) ε) (cocompact (ι → E)) atTop := by
  apply tendsto_atTop.mpr
  intro b
  have h := (tendsto_norm_cocompact_atTop (E:=ι → E)).const_mul_atTop he
  filter_upwards [tendsto_atTop.mp h (b + (Fintype.card ι:ℝ)^2 + ε)] with f hf
  have hsum : 0 ≤ ∑ i, ∑ j, entry f i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => entry_nonneg _ _ _
  have hnorm : ‖f‖ ≤ (∑ i, ‖f i‖^2) + 1 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi : ‖f i‖^2 ≤ ∑ j, ‖f j‖^2 :=
      single_le_sum (f:=fun j => ‖f j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith [sq_nonneg (‖f i‖ - 1)]
  unfold trial
  nlinarith [mul_le_mul_of_nonneg_left hnorm he.le, sq_nonneg (Fintype.card ι:ℝ)]

theorem trial_gap {ε : ℝ} (he : 0 < ε) {f : ι → E} (hf : trial ε f < 0)
    {i j : ι} (hij : i ≠ j) : gap (Fintype.card ι) < ‖f i - f j‖ := by
  by_contra! hn
  have hwall : (Fintype.card ι:ℝ)^2 ≤ entry f i j := by
    rw [entry,if_neg hij]
    exact wall_large hn
  have ht : entry f i j ≤ ∑ i, ∑ j, entry f i j := by
    refine (single_le_sum (f:=entry f i) (fun _ _ => entry_nonneg _ _ _) (mem_univ j)).trans ?_
    exact single_le_sum (f:=fun k => ∑ j, entry f k j)
      (fun _ _ => sum_nonneg fun _ _ => entry_nonneg _ _ _) (mem_univ i)
  exact (not_le_of_gt hf) (add_nonneg (div_nonneg (sub_nonneg.mpr (hwall.trans ht)) (by norm_num))
    (mul_nonneg he.le (sum_nonneg fun _ _ => sq_nonneg _)))

end LJ.Stability.Bond
end
