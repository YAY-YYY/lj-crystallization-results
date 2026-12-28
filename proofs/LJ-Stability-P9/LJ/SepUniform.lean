import LJ.Sinc
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! The projection of spherical area onto any unit axis is uniform. -/
noncomputable section
namespace LJ.Stability.Bond
open Finset Filter
open scoped Classical RealInnerProductSpace

open MeasureTheory LJ.Angular

def proj (e : E) (u : Dir) := ⟪e,u.val⟫

theorem cont_proj (e : E) : Continuous (proj e) := by unfold proj;fun_prop

theorem char_parts {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = (∫ x, Real.cos (t*x) ∂μ) ∧
    (charFun μ t).im = (∫ x, Real.sin (t*x) ∂μ) := by
  let f := fun x : ℝ => Complex.exp ((↑(t*x) : ℂ)*Complex.I)
  have hi : Integrable f μ := by
    refine (integrable_const (1:ℝ)).mono' (by apply Continuous.aestronglyMeasurable;unfold f;fun_prop) (ae_of_all μ fun x => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  rw [charFun_apply_real]
  simp only [← Complex.ofReal_mul]
  constructor
  · change RCLike.re (∫ x, f x ∂μ) = _
    rw [← integral_re hi]
    exact integral_congr_ae (ae_of_all μ fun _ => Complex.exp_ofReal_mul_I_re _)
  · change RCLike.im (∫ x, f x ∂μ) = _
    rw [← integral_im hi]
    exact integral_congr_ae (ae_of_all μ fun _ => Complex.exp_ofReal_mul_I_im _)

theorem sin_odd (t : ℝ) (e : E) : (∫ u, Real.sin (t*proj e u) ∂σ) = 0 := by
  let g := LinearIsometryEquiv.neg ℝ (E:=E)
  have he (u : Dir) : proj e (turn g u) = -proj e u := inner_neg_right _ _
  have h := turn_integral g (f:=fun u => Real.sin (t*proj e u))
    (by unfold proj;fun_prop)
  simp only [he,mul_neg,Real.sin_neg,integral_neg] at h
  linarith

def slab : Measure ℝ := ENNReal.ofReal (area/2) • volume.restrict (Set.Ioc (-1:ℝ) 1)

instance : IsFiniteMeasure slab := by
  constructor
  rw [slab,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem slab_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂slab) = area/2 * ∫ x in (-1:ℝ)..1, f x := by
  rw [slab,integral_smul_measure,ENNReal.toReal_ofReal (by have := area_pos;positivity),
    smul_eq_mul,intervalIntegral.integral_of_le (by norm_num)]

theorem char_slab (t : ℝ) :
    (charFun slab t).re = area * sinc t ∧ (charFun slab t).im = 0 := by
  rw [(char_parts t).1,(char_parts t).2,slab_integral,slab_integral]
  by_cases ht : t = 0
  · subst t; simp;ring
  rw [intervalIntegral.integral_comp_mul_left Real.cos ht,
    intervalIntegral.integral_comp_mul_left Real.sin ht,integral_cos,integral_sin,
    mul_neg,mul_one,Real.sin_neg,Real.cos_neg,sinc,if_neg ht,smul_eq_mul,smul_eq_mul]
  constructor <;> ring

theorem map_proj {e : E} (he : ‖e‖ = 1) : σ.map (proj e) = slab := by
  apply Measure.ext_of_charFun
  funext t
  apply Complex.ext
  · rw [(char_slab t).1,(char_parts t).1,integral_map (cont_proj e).measurable.aemeasurable
      (by apply Continuous.aestronglyMeasurable;fun_prop)]
    have h := wave_formula t e
    simp only [wave,real_inner_smul_left,he,mul_one] at h
    exact h
  · rw [(char_slab t).2,(char_parts t).2,integral_map (cont_proj e).measurable.aemeasurable
      (by apply Continuous.aestronglyMeasurable;fun_prop)]
    exact sin_odd t e

theorem latitude {e : E} (he : ‖e‖ = 1) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ u, f (1-proj e u) ∂σ) = area/2 * ∫ x in (0:ℝ)..2, f x := by
  have ha : Measurable (fun t : ℝ => f (1-t)) :=
    hf.comp (measurable_const.sub measurable_id)
  rw [← integral_map (cont_proj e).measurable.aemeasurable ha.aestronglyMeasurable,
    map_proj he,slab_integral,intervalIntegral.integral_comp_sub_left]
  norm_num

end LJ.Stability.Bond
end
