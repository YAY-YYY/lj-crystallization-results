import LJ.SepRotate

/-! The conditional averages of 1, t, P₂(t) on each latitude circle. -/
noncomputable section
namespace LJ.Stability.Bond
open Finset Filter
open scoped Classical RealInnerProductSpace

open MeasureTheory LJ.Angular

theorem look_axis {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (α β : ℝ) {n : E} (hn : ‖n‖ = 1) {s : ℝ} (hs : ⟪n,axis 0⟫ = s) :
    look f α β (axis 0) n = look f (α*s) (β*p₂ s) (axis 0) (axis 0) := by
  let t := Real.sqrt (1-s^2)
  have hs1 : |s| ≤ 1 := by
    have h := abs_real_inner_le_norm n (axis 0)
    rw [hs,axis_norm,hn,mul_one] at h
    exact h
  have hst : s^2+t^2 = 1 := by
    have hl := abs_le.mp hs1
    rw [show t^2=1-s^2 by exact Real.sq_sqrt (by nlinarith [hl.1,hl.2])]
    ring
  have hs' (w : ℝ) (hw : w^2=t^2) (i : Fin 3) (hi : i ≠ 0) :
      look f α β (axis 0) n = look f α β (axis 0) (side s w i) := by
    apply look_same hf
    · rw [hs,side_inner _ _ hi]
    · rw [hn,side_unit (by rw [hw,hst]) hi]
  let F := fun v u => f (proj (axis 0) u) * weight α β v u
  have hF (v : E) : Integrable (F v) σ := look_int hf hb α β _ _
  have h2 (v w : E) : Integrable (fun u => F v u + F w u) σ := (hF _).add (hF _)
  have h3 (v w x : E) : Integrable (fun u => F v u + F w u + F x u) σ :=
    (h2 _ _).add (hF _)
  have e1 := hs' t rfl 1 (by decide)
  have e2 := hs' (-t) (neg_sq _) 1 (by decide)
  have e3 := hs' t rfl 2 (by decide)
  have e4 := hs' (-t) (neg_sq _) 2 (by decide)
  have eq (u : Dir) : F (side s t 1) u + F (side s (-t) 1) u +
      F (side s t 2) u + F (side s (-t) 2) u =
      4 * (f (proj (axis 0) u) * weight (α*s) (β*p₂ s) (axis 0) u) := by
    simp only [F,weight,side_proj,← mul_add,mul_left_comm (4:ℝ)]
    simp only [proj,inner_axis]
    exact congrArg (f (u.val 0) * ·) (avg_four α β s t _ _ _ hst (unit_sum u))
  have he := integral_congr_ae (ae_of_all σ eq)
  rw [integral_add (h3 _ _ _) (hF _),
    integral_add (h2 _ _) (hF _),integral_add (hF _) (hF _),integral_const_mul] at he
  unfold F at he
  unfold look at *
  linarith only [e1,e2,e3,e4,he]

theorem look_formula {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (α β : ℝ) {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    look f α β e n = look f (α*⟪n,e⟫) (β*p₂ ⟪n,e⟫) e e := by
  let g := (Submodule.span ℝ {e-axis 0})ᗮ.reflection
  have hge : g e = axis 0 := Submodule.reflection_sub (he.trans (axis_norm _).symm)
  have hgn : ‖g n‖ = 1 := (g.norm_map _).trans hn
  have hgi := g.inner_map_map n e
  rw [hge] at hgi
  rw [← look_map hf α β g,← look_map hf (α*⟪n,e⟫) (β*p₂ ⟪n,e⟫) g,hge]
  exact look_axis hf hb α β hgn hgi

theorem observe {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (α β : ℝ) {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    (∫ u, f (1-proj e u) * weight α β n u ∂σ) =
    area/2 * ∫ x in (0:ℝ)..2, f x * wt (α*⟪n,e⟫) (β*p₂ ⟪n,e⟫) (1-x) := by
  let F := fun x => f x * wt (α*⟪n,e⟫) (β*p₂ ⟪n,e⟫) (1-x)
  have hF : Measurable F :=
    hf.mul (Continuous.measurable (by unfold wt p₂;fun_prop))
  have h := look_formula (f:=fun t => f (1-t)) (hf.comp (measurable_const.sub measurable_id))
    (fun _ => hb _) α β he hn
  change look (fun t => f (1-t)) α β e n = area/2 * ∫ x in (0:ℝ)..2, F x
  rw [h,← latitude he hF]
  simp only [look,F,weight,sub_sub_cancel]

end LJ.Stability.Bond
end
