import LJ.Remainder

/-! Uniform quadratic estimates on the twelve nearest bonds and on all farther bonds. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000

variable {l r x y : ℝ}

theorem bend_drop (hl : 0 < l) (lr : l ≤ r) (hr : r ≤ 11/10) : bend r ≤ bend l := by
  rcases lr.eq_or_lt with e|e
  · rw [e]
  obtain ⟨z,hz,t⟩ := Screen.mvt _ _ (fun _ => deriv_bend) hl e
  have hp := hl.trans hz.1
  have hu := pow_le_pow_left₀ hp.le (hz.2.le.trans hr) 3
  have h : third z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith only [t,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr lr)]

theorem bend_rise (hl : 8/5 ≤ l) (lr : l ≤ r) : bend l ≤ bend r := by
  rcases lr.eq_or_lt with e|e
  · rw [e]
  obtain ⟨z,hz,t⟩ := Screen.mvt _ _ (fun _ => deriv_bend) (by linarith) e
  have hp : 0 < z := by linarith [hz.1]
  have hu := pow_le_pow_left₀ (by norm_num) (hl.trans hz.1.le) 3
  have h : 0 ≤ third z := div_nonneg (by linarith) (by positivity)
  linarith only [t,mul_nonneg h (sub_nonneg.mpr lr)]

theorem near_avg (hx : 0 < x) (hy : 0 < y) (a : x ≤ 945/1000) (b : y ≤ 1038/1000) :
    12 ≤ avg x y := by
  have e := avg_eq (by norm_num : (0:ℝ) < 945/1000) (by norm_num : (0:ℝ) < 1038/1000)
  have h : 12 ≤ avg (945/1000) (1038/1000) := by
    norm_num [V,slope] at e
    linarith
  refine h.trans (intervalIntegral.integral_mono_on zero_le_one
    (kernel_int (by norm_num) (by norm_num)) (kernel_int hx hy) ?_)
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  apply bend_drop (mix_pos hx hy ht) (mix_le a b ht)
  simpa only [mix_self] using mix_le (show (945/1000:ℝ) ≤ 11/10 by norm_num)
    (show (1038/1000:ℝ) ≤ 11/10 by norm_num) ht

theorem near_V (hx : 0 < x) (hy : 0 < y) (a : x ≤ 945/1000) (b : y ≤ 1038/1000) :
    V x+slope x*(y-x)+12*(y-x)^2 ≤ V y := by
  have e := mul_le_mul_of_nonneg_right (near_avg hx hy a b) (sq_nonneg (y-x))
  linarith only [e,avg_eq hx hy]

def charge (r : ℝ) := (22*r^3-50)/r^8

theorem charge_pos (h : 2 ≤ r) : 0 ≤ charge r := by
  unfold charge
  exact div_nonneg (by linarith [pow_le_pow_left₀ (by norm_num) h 3]) (by positivity)

theorem outer_base (h : 2 ≤ r) : -charge r ≤ avg (94/100*r) (8/10*r) := by
  have hr : 0 < r := by linarith
  have p : 0 < (94/100:ℝ)*r := by positivity
  have q : 0 < (8/10:ℝ)*r := by positivity
  have g : 0 < (8/10*r-94/100*r)^2 := sq_pos_of_ne_zero (by linarith)
  rw [← mul_le_mul_iff_of_pos_right g,avg_eq p q]
  unfold charge V slope
  field_simp
  ring_nf
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_pos hr 60,pow_pos hr 63]

theorem outer_avg (h : 2 ≤ r) (a : 94/100*r ≤ x) (b : 8/10*r ≤ y) :
    -charge r ≤ avg x y := by
  have hr : 0 < r := by linarith
  refine (outer_base h).trans (intervalIntegral.integral_mono_on zero_le_one
    (kernel_int (by positivity) (by positivity)) (kernel_int (by linarith) (by linarith)) ?_)
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  apply bend_rise _ (mix_le a b ht)
  simpa only [mix_self] using mix_le (show (8/5:ℝ) ≤ 94/100*r by linarith)
    (show (8/5:ℝ) ≤ 8/10*r by linarith) ht

theorem outer_V (h : 2 ≤ r) (a : 94/100*r ≤ x) (b : 8/10*r ≤ y) :
    V x+slope x*(y-x)-charge r*(y-x)^2 ≤ V y := by
  have e := mul_le_mul_of_nonneg_right (outer_avg h a b) (sq_nonneg (y-x))
  linarith only [e,avg_eq (by linarith : 0 < x) (by linarith : 0 < y)]

theorem slope_bound (h : 2 ≤ r) (a : 94/100*r ≤ x) : slope x ≤ 8/r^4 := by
  have hx : 0 < x := by linarith
  have hr : 0 < r := by linarith
  calc
    _ ≤ 6*x^3/x^7 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 6/x^4 := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [pow_le_pow_left₀ (by positivity) a 4,pow_nonneg hr.le 4]

end LJ.Rigid
end
