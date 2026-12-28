import LJ.SepUniform

/-! Use isometries fixing a specified axis to average a quadratic direction weight. -/
noncomputable section
namespace LJ.Stability.Bond
open Finset Filter
open scoped Classical RealInnerProductSpace

open MeasureTheory LJ.Angular

def p₂ (t : ℝ) := (3*t^2-1)/2
def wt (α β t : ℝ) := 1 + α*t + β*p₂ t
def weight (α β : ℝ) (n : E) (u : Dir) := wt α β (proj n u)
def look (f : ℝ → ℝ) (α β : ℝ) (e n : E) :=
  ∫ u, f (proj e u) * weight α β n u ∂σ

theorem cont_weight (α β : ℝ) (n : E) : Continuous (weight α β n) := by
  unfold weight wt p₂ proj
  fun_prop

theorem look_int {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (α β : ℝ) (e n : E) :
    Integrable (fun u => f (proj e u) * weight α β n u) σ := by
  apply (integ (cont_weight α β n)).bdd_mul
  · exact (hf.comp (cont_proj e).measurable).aestronglyMeasurable
  · exact ⟨1,fun u => by rw [Real.norm_eq_abs];exact hb _⟩

theorem look_map {f : ℝ → ℝ} (hf : Measurable f) (α β : ℝ)
    (g : E ≃ₗᵢ[ℝ] E) (e n : E) :
    look f α β (g e) (g n) = look f α β e n := by
  let F := fun u => f (proj (g e) u) * weight α β (g n) u
  have hm : Measurable F :=
    (hf.comp (cont_proj _).measurable).mul (cont_weight _ _ _).measurable
  have h := integral_map (μ:=σ) (turn_continuous g).measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [turn_map] at h
  simpa only [F,look,weight,proj,turn,g.inner_map_map] using h

theorem look_same {f : ℝ → ℝ} (hf : Measurable f) (α β : ℝ)
    {e n m : E} (hs : ⟪n,e⟫ = ⟪m,e⟫) (hn : ‖n‖ = ‖m‖) :
    look f α β e n = look f α β e m := by
  let g := (Submodule.span ℝ {n-m})ᗮ.reflection
  have he : g e = e := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by rw [inner_sub_left,hs,sub_self]))
  have hg : g n = m := Submodule.reflection_sub hn
  rw [← look_map hf α β g e n,he,hg]

def side (s t : ℝ) (i : Fin 3) : E := s • axis 0 + t • axis i

theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

theorem side_unit {s t : ℝ} (hs : s^2+t^2=1) {i : Fin 3} (hi : i ≠ 0) :
    ‖side s t i‖ = 1 := by
  have h : ‖side s t i‖^2 = 1 := by
    rw [side,norm_add_sq_real,real_inner_smul_left,inner_smul_right,inner_axis]
    simp only [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,sq_abs]
    simp [axis,EuclideanSpace.single_apply,Ne.symm hi,hs]
  nlinarith [norm_nonneg (side s t i)]

theorem side_inner (s t : ℝ) {i : Fin 3} (hi : i ≠ 0) :
    ⟪side s t i,axis 0⟫ = s := by
  rw [side,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_axis,inner_axis]
  simp [axis,EuclideanSpace.single_apply,hi]

theorem side_proj (s t : ℝ) (i : Fin 3) (u : Dir) :
    proj (side s t i) u = s*(u.val 0) + t*(u.val i) := by
  rw [proj,side,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_axis,inner_axis]

theorem avg_four (α β s t x y z : ℝ) (hst : s^2+t^2=1) (hxyz : x^2+y^2+z^2=1) :
    wt α β (s*x+t*y) + wt α β (s*x+(-t)*y) +
    wt α β (s*x+t*z) + wt α β (s*x+(-t)*z) =
    4*wt (α*s) (β*p₂ s) x := by
  unfold wt p₂
  linear_combination 3*β*(y^2+z^2)*hst + 3*β*(1-s^2)*hxyz

end LJ.Stability.Bond
end
