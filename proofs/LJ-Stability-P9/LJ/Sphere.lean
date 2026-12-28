import LJ.Model
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Orthogonal invariance and elementary integration on the unit sphere. -/
noncomputable section
namespace LJ.Angular
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

abbrev Dir := sphere (0:E) 1
abbrev σ : Measure Dir := (volume : Measure E).toSphere
def area : ℝ := σ.real univ

theorem area_pos : 0 < area := by
  rw [area, Measure.toSphere_real_apply_univ, finrank_euclideanSpace, Fintype.card_fin]
  exact mul_pos (by norm_num) (ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
    measure_ball_lt_top.ne)

@[simp] theorem unit (u : Dir) : ‖u.val‖ = 1 := by simp

theorem unit_le (u : Dir) (i : Fin 3) : |u.val i| ≤ 1 := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u.val i)

theorem unit_sum (u : Dir) : u.val 0 ^ 2 + u.val 1 ^ 2 + u.val 2 ^ 2 = 1 := by
  have h := PiLp.norm_sq_eq_of_L2 _ u.val
  rw [unit, one_pow, Fin.sum_univ_three] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h.symm

def turn (g : E ≃ₗᵢ[ℝ] E) (u : Dir) : Dir := ⟨g u.val, by simp [mem_sphere]⟩

theorem turn_continuous (g : E ≃ₗᵢ[ℝ] E) : Continuous (turn g) :=
  (g.continuous.comp continuous_subtype_val).subtype_mk _

theorem turn_map (g : E ≃ₗᵢ[ℝ] E) : σ.map (turn g) = σ := by
  have hg := (turn_continuous g).measurable
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hg hs, Measure.toSphere_apply' _ (hg hs), Measure.toSphere_apply' _ hs]
  congr 1
  have h : Ioo (0:ℝ) 1 • Subtype.val '' (turn g ⁻¹' s) =
      g ⁻¹' (Ioo (0:ℝ) 1 • Subtype.val '' s) := by
    ext x
    constructor
    · rintro ⟨a,ha,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨a,ha,g u.val,⟨turn g u,hu,rfl⟩,(map_smul g a _).symm⟩
    · rintro ⟨a,ha,_,⟨u,hu,rfl⟩,hx⟩
      have e : turn g (turn g.symm u) = u := Subtype.ext (g.apply_symm_apply _)
      refine ⟨a,ha,g.symm u.val,⟨turn g.symm u, ?_,rfl⟩,g.injective ?_⟩
      · rw [mem_preimage, e]; exact hu
      · rw [map_smul, g.apply_symm_apply]; exact hx
  rw [h]
  exact g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding _

theorem turn_integral (g : E ≃ₗᵢ[ℝ] E) {f : Dir → ℝ} (hf : Continuous f) :
    ∫ u, f (turn g u) ∂σ = ∫ u, f u ∂σ := by
  rw [← integral_map (turn_continuous g).measurable.aemeasurable hf.aestronglyMeasurable,
    turn_map]

theorem integ {f : Dir → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def wave (x : E) : ℝ := ∫ u : Dir, Real.cos ⟪x, u.val⟫ ∂σ

theorem wave_map (g : E ≃ₗᵢ[ℝ] E) (x : E) : wave (g x) = wave x := by
  unfold wave
  rw [← turn_integral g (f := fun u => Real.cos ⟪g x, u.val⟫) (by fun_prop)]
  simp only [turn, g.inner_map_map]

theorem radial {x y : E} (h : ‖x‖ = ‖y‖) : wave x = wave y := by
  have e := wave_map (Submodule.span ℝ {x-y})ᗮ.reflection x
  rw [Submodule.reflection_sub h] at e
  exact e.symm

theorem mixed_zero {x y : E} (h : ⟪x,y⟫ = (0:ℝ)) (t : ℝ) :
    ∫ u : Dir, ⟪y,u.val⟫ * Real.sin (t*⟪x,u.val⟫) ∂σ = 0 := by
  let g := (Submodule.span ℝ {x}).reflection
  have hx : g x = x := Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hy : g y = -y := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)
  have hy' (u : Dir) : ⟪y, (turn g u).val⟫ = -⟪y,u.val⟫ := by
    have e := g.inner_map_map y u.val
    rw [hy, inner_neg_left] at e
    exact neg_eq_iff_eq_neg.mp e
  have hx' (u : Dir) : ⟪x, (turn g u).val⟫ = ⟪x,u.val⟫ := by
    have e := g.inner_map_map x u.val
    rw [hx] at e
    exact e
  have e := turn_integral g (f := fun u => ⟪y,u.val⟫ * Real.sin (t*⟪x,u.val⟫)) (by fun_prop)
  simp only [hx',hy',neg_mul,integral_neg] at e
  linarith

end LJ.Angular
end
