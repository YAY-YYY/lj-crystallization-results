import LJ.Sphere

/-! The 3-dimensional spherical average via its radial differential equation.
No special-function formula for angular integration is assumed. -/

noncomputable section
namespace LJ.Angular
open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace

theorem differentiate {f g : ℝ → Dir → ℝ} (x : ℝ)
    (cf : ∀ t, Continuous (f t)) (cg : Continuous (Function.uncurry g))
    (h : ∀ t u, HasDerivAt (fun s => f s u) (g t u) t) :
    HasDerivAt (fun t => ∫ u, f t u ∂σ) (∫ u, g x u ∂σ) x := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_univ (X := Dir))).exists_bound_of_continuousOn cg.continuousOn
  have hgc : Continuous (g x) := cg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (by norm_num : (0:ℝ) < 1) (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    (integ (cf x)) hgc.aestronglyMeasurable
    (ae_of_all _ fun u t ht => hC (t,u) ⟨ball_subset_closedBall ht,mem_univ _⟩)
    (integrable_const C) (ae_of_all _ fun u t _ => h t u)).2

def av (t : ℝ) := ∫ u : Dir, Real.cos (t*u.val 0) ∂σ
def avD (t : ℝ) := ∫ u : Dir, -Real.sin (t*u.val 0) * u.val 0 ∂σ
def avDD (t : ℝ) := ∫ u : Dir, -Real.cos (t*u.val 0) * u.val 0 ^ 2 ∂σ

def axis (i : Fin 3) : E := EuclideanSpace.single i 1

@[simp] theorem inner_axis (i : Fin 3) (v : E) : ⟪axis i,v⟫ = v i := by
  simp [axis, EuclideanSpace.inner_single_left]

theorem av_diff (x : ℝ) : HasDerivAt av (avD x) x := by
  apply differentiate (f := fun t u => Real.cos (t*u.val 0))
    (g := fun t u => -Real.sin (t*u.val 0) * u.val 0) x
  · intro t; simp only [← inner_axis]; fun_prop
  · unfold Function.uncurry; simp only [← inner_axis]; fun_prop
  · intro t u
    simpa using ((hasDerivAt_id' t).mul_const (u.val 0)).cos

theorem avD_diff (x : ℝ) : HasDerivAt avD (avDD x) x := by
  apply differentiate (f := fun t u => -Real.sin (t*u.val 0) * u.val 0)
    (g := fun t u => -Real.cos (t*u.val 0) * u.val 0 ^ 2) x
  · intro t; simp only [← inner_axis]; fun_prop
  · unfold Function.uncurry; simp only [← inner_axis]; fun_prop
  · intro t u
    convert (((hasDerivAt_id' t).mul_const (u.val 0)).sin.neg.mul_const (u.val 0)) using 1
    ring

theorem transverse (i : Fin 3) (hi : i ≠ 0) (t : ℝ) :
    avD t = ∫ u : Dir, -t * Real.cos (t*u.val 0) * u.val i ^ 2 ∂σ := by
  let f (s : ℝ) (u : Dir) := (u.val i + s*u.val 0) * Real.sin (t*(u.val 0 - s*u.val i))
  have h (s : ℝ) : (∫ u : Dir, f s u ∂σ) = 0 := by
    have hxy : ⟪axis 0 - s • axis i, axis i + s • axis 0⟫ = (0:ℝ) := by
      simp [inner_sub_left, real_inner_smul_left, inner_axis, axis, EuclideanSpace.single_apply,
        hi, Ne.symm hi, EuclideanSpace.inner_single_left]
    simpa only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_axis, f] using
      mixed_zero hxy t
  let g (s : ℝ) (u : Dir) :=
    u.val 0 * Real.sin (t*(u.val 0 - s*u.val i)) +
    (u.val i + s*u.val 0) * (Real.cos (t*(u.val 0 - s*u.val i)) * (t * -u.val i))
  have d : HasDerivAt (fun s => ∫ u, f s u ∂σ) (∫ u, g 0 u ∂σ) 0 := by
    apply differentiate (f := f) (g := g) 0
    · intro s; unfold f; simp only [← inner_axis]; fun_prop
    · unfold Function.uncurry g; simp only [← inner_axis]; fun_prop
    · intro s u
      have d1 := ((hasDerivAt_id' s).mul_const (u.val 0)).const_add (u.val i)
      have d2 := ((((hasDerivAt_id' s).mul_const (u.val i)).const_sub (u.val 0)).const_mul t).sin
      simpa [f,g] using d1.mul d2
  simp_rw [h] at d
  have hz := d.unique (hasDerivAt_const 0 (0:ℝ))
  have he : g 0 = fun u : Dir => -t * Real.cos (t*u.val 0) * u.val i ^ 2 -
      (-Real.sin (t*u.val 0) * u.val 0) := by
    funext u; simp only [g, zero_mul, add_zero, sub_zero]; ring
  rw [he, integral_sub (integ (by simp only [← inner_axis]; fun_prop)) (integ (by simp only [← inner_axis]; fun_prop))] at hz
  exact (sub_eq_zero.mp hz).symm

theorem radial_ode (t : ℝ) : 2*avD t + t*avDD t = -(t*av t) := by
  rw [two_mul, transverse 1 (by decide)]
  nth_rw 1 [← transverse 1 (by decide)]
  rw [transverse 2 (by decide)]
  unfold avDD av
  rw [← integral_const_mul, ← integral_const_mul, ← integral_neg,
    ← integral_add (integ (by simp only [← inner_axis]; fun_prop)) (integ (by simp only [← inner_axis]; fun_prop)),
    ← integral_add (integ (by simp only [← inner_axis]; fun_prop)) (integ (by simp only [← inner_axis]; fun_prop))]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  dsimp
  linear_combination (-t * Real.cos (t*u.val 0)) * unit_sum u

end LJ.Angular
end
