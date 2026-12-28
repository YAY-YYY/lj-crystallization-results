import LJ.Tight.Moments
import LJ.SepAverage

/-! Reduction of the weighted probe integral to its first three moments. -/
noncomputable section
namespace LJ.Stability.Bond.Refined
open Finset Filter
open scoped Classical RealInnerProductSpace

open MeasureTheory LJ.Angular

theorem mono_int {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (j : ℕ) :
    Integrable (fun x => f x * x^j) (volume.restrict (Set.Ioc 0 2)) := by
  have hi : IntegrableOn (fun x : ℝ => x^j) (Set.Ioc 0 2) volume :=
    ((continuous_id'.pow j).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  exact hi.bdd_mul hf.aestronglyMeasurable ⟨1,fun x => by rw [Real.norm_eq_abs];exact hb x⟩

theorem wt_mono {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (α β : ℝ) :
    (∫ x in (0:ℝ)..2, f x * wt α β (1-x)) =
      (1+α+β)*mono 0 f + (-α-3*β)*mono 1 f + (3*β/2)*mono 2 f := by
  have he (x : ℝ) : f x * wt α β (1-x) =
      (1+α+β)*(f x*x^0) + (-α-3*β)*(f x*x^1) + (3*β/2)*(f x*x^2) := by
    unfold wt p₂
    ring
  have hi (j : ℕ) (a : ℝ) :
      Integrable (fun x => a*(f x*x^j)) (volume.restrict (Set.Ioc 0 2)) :=
    (mono_int hf hb j).const_mul _
  have hi' (a b : ℝ) :
      Integrable (fun x => a*(f x*x^0) + b*(f x*x^1)) (volume.restrict (Set.Ioc 0 2)) :=
    (hi _ _).add (hi _ _)
  simp_rw [he]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_add (hi' _ _) (hi _ _),
    integral_add (hi _ _) (hi _ _),integral_const_mul,integral_const_mul,integral_const_mul]
  rfl

theorem wt_area {n : E} (hn : ‖n‖ = 1) (α β : ℝ) : (∫ u, weight α β n u ∂σ) = area := by
  have h := observe (f:=fun _ => 1) measurable_const (fun _ => by norm_num) α β hn hn
  rw [wt_mono measurable_const (fun _ => by norm_num),real_inner_self_eq_norm_sq,hn] at h
  have hm (j : ℕ) : mono j (fun _ => 1) = (2:ℝ)^(j+1)/(j+1) := by
    unfold mono
    simp only [one_mul]
    rw [← intervalIntegral.integral_of_le (by norm_num),integral_pow,
      zero_pow (by omega : j+1 ≠ 0),sub_zero]
  simp only [one_mul,hm,p₂] at h
  norm_num at h
  rw [h]
  ring

def term (u v w s M N L : ℝ) :=
  4*u*M + 4*v*s*(M-N) + w*(3*s^2-1)*(2*M-6*N+3*L)

def score (u v w R r s : ℝ) :=
  term u v w s (m0 c R r (H R r a) (H R r c))
    (m1 c R r (H R r a) (H R r c)) (m2 c R r (H R r a) (H R r c))

theorem cap_integral {R r : ℝ} (hR : a ≤ R) (hr : 0 < r) (α β : ℝ)
    {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    (∫ u, capF R r (1-proj e u) * weight α β n u ∂σ) =
      area * score 1 α β R r ⟪n,e⟫ / (8 * den R r) := by
  rw [observe (cap_meas _ _) (cap_abs _ _) α β he hn,
    wt_mono (cap_meas _ _) (cap_abs _ _),moment0 hR hr,moment1 hR hr,moment2 hR hr,
    score,term,p₂]
  have hp := den_pos hR hr
  field_simp
  ring

end LJ.Stability.Bond.Refined
end
