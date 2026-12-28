import LJ.HeatIntegral
import LJ.Sinc

/-! A lower estimate independent of lateral registry on every distant layer. -/
noncomputable section
namespace LJ
open Real MeasureTheory Finset
namespace Theta

theorem sum_cost (P : Plane) {t : ℝ} (ht : 0 < t) (x y z : ℝ) (I J : Finset ℤ) :
    (∑ j ∈ J, ∑ i ∈ I, cost (P.loc x y i j + z^2) t) ≤
      π/P.area*(mono 1 (z^2) t*profile P t) := by
  let a := t^2 * exp (-(z^2*t)) * weight t
  have ha : 0 ≤ a := mul_nonneg (by positivity) (weight_nn _)
  calc
    _ ≤ ∑ j ∈ J, ∑ i ∈ I, a * exp (-t*P.loc x y i j) := sum_le_sum fun j _ =>
      sum_le_sum fun i _ => cost_upper _ _ _
    _ ≤ a * (π / (t * P.area) * (peakAt P.a t * peakAt P.b t)) := by
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left (heat P ht x y I J) ha
    _ = _ := by
      unfold a mono profile
      have hp := P.area_pos
      field_simp
      ring

def Valid (P : Plane) (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, ∀ z : ℝ, 0 < z → ∀ I : Finset ℤ,
    -(π/P.area) * f z ≤ ∑ j ∈ I, ∑ i ∈ I, V (P.loc x y i j + z^2)

theorem of_profile (P : Plane) (f : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hi : ∀ z, 0 < z → IntegrableOn (W z) (Set.Ioi 0))
    (he : ∀ z, 0 < z → (∫ t in Set.Ioi (0:ℝ), W z t) = f z)
    (hw : ∀ z t, 0 < t → mono 1 (z^2) t*profile P t ≤ W z t) : Valid P f := by
  intro x y z hz I
  let g (j i : ℤ) := cost (P.loc x y i j + z^2)
  have hq (i j) : 0 < P.loc x y i j + z^2 :=
    add_pos_of_nonneg_of_pos (P.loc_nonneg _ _ _ _) (by positivity)
  have hg (j i) : IntegrableOn (g j i) (Set.Ioi 0) := cost_int (hq i j)
  have hs : Integrable (fun t => ∑ j ∈ I, ∑ i ∈ I, g j i t) (volume.restrict (Set.Ioi 0)) :=
    integrable_finset_sum _ (fun j _ => integrable_finset_sum _ (fun i _ => hg _ _))
  have h : (∫ t in Set.Ioi (0:ℝ), ∑ j ∈ I, ∑ i ∈ I, g j i t) ≤
      ∫ t in Set.Ioi (0:ℝ), π/P.area * W z t := by
    apply integral_mono_ae hs ((hi z hz).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (sum_cost P ht x y z I I).trans (mul_le_mul_of_nonneg_left (hw z t ht)
      (div_nonneg pi_pos.le P.area_pos.le))
  rw [← integral_double I g hg,integral_const_mul,he z hz] at h
  simp only [g,cost_formula (hq _ _),sum_neg_distrib] at h
  linarith

def rough (z : ℝ) := (400/1000)*cut (22/5) z + (621/1000)*cut 5 z

theorem valid_rough (P : Plane) : Valid P rough := by
  apply of_profile P rough
    (fun z t => (400/1000)*window (22/5) (z^2) t + (621/1000)*window 5 (z^2) t)
  · intro z hz
    exact ((window_int _ (by positivity : 0 < z^2)).const_mul _).add
      ((window_int _ (by positivity : 0 < z^2)).const_mul _)
  · intro z hz
    have hs : 0 < z^2 := by positivity
    rw [integral_add ((window_int _ hs).const_mul _) ((window_int _ hs).const_mul _),
      integral_const_mul,integral_const_mul,cut_formula (by norm_num) hz,cut_formula (by norm_num) hz]
    rfl
  intro z t ht
  have hm : 0 ≤ mono 1 (z^2) t := by unfold mono;positivity
  unfold window
  rcases le_or_gt t (22/5) with h|h
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr h),
      Set.indicator_of_mem (Set.mem_Iic.mpr (by linarith : t ≤ 5))]
    linarith [mul_le_mul_of_nonneg_left (uniform P ht) hm]
  rw [Set.indicator_of_not_mem (Set.not_mem_Iic.mpr h)]
  rcases le_or_gt t 5 with hl|hl
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hl)]
    linarith [mul_le_mul_of_nonneg_left (high P h.le) hm]
  simp [Set.indicator_of_not_mem (Set.not_mem_Iic.mpr hl),profile,weight_off hl.le]

def fine (d z : ℝ) := 1/z^4 - 24*d/z^10 + 1260*d^2/z^16

theorem valid_fine (P : Plane) {d : ℝ} (hd : 0 ≤ d)
    (h : coeff P.a + coeff P.b + d ≤ 1/120) : Valid P (fine d) := by
  apply of_profile P (fine d) (fun z t => mono 1 (z^2) t -
    d * mono 4 (z^2) t + (d^2/4) * mono 7 (z^2) t)
  · intro z hz
    have hs : 0 < z^2 := by positivity
    exact ((mono_int 1 hs).sub ((mono_int 4 hs).const_mul _)).add ((mono_int 7 hs).const_mul _)
  · intro z hz
    have hs : 0 < z^2 := by positivity
    have hi : IntegrableOn (fun t => mono 1 (z^2) t - d * mono 4 (z^2) t) (Set.Ioi 0) :=
      (mono_int 1 hs).sub ((mono_int 4 hs).const_mul _)
    rw [integral_add hi ((mono_int 7 hs).const_mul _),
      integral_sub (mono_int 1 hs) ((mono_int 4 hs).const_mul _),
      integral_const_mul, integral_const_mul,mono_formula 1 hs,mono_formula 4 hs,mono_formula 7 hs]
    norm_num [fine,Nat.factorial]
    ring
  intro z t ht
  refine (mul_le_mul_of_nonneg_left (improved P ht hd h) (by unfold mono;positivity :
    0 ≤ mono 1 (z^2) t)).trans_eq ?_
  unfold mono
  ring

end Theta
end LJ
end
