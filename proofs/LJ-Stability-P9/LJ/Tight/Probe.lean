import LJ.Tight.Weight

/-! Integrating the pointwise packing inequality against a direction weight. -/
noncomputable section
namespace LJ.Stability.Bond.Refined
open Finset Filter
open scoped Classical RealInnerProductSpace

open MeasureTheory LJ.Angular

def GoodWeight (α β : ℝ) : Prop := ∀ t : ℝ, |t| ≤ 1 → 0 ≤ wt α β t

theorem weight_nn {α β : ℝ} (h : GoodWeight α β) {n : E} (hn : ‖n‖ = 1) (u : Dir) :
    0 ≤ weight α β n u := by
  apply h
  have hh := abs_real_inner_le_norm n u.val
  rw [hn,unit,one_mul] at hh
  exact hh

theorem profile_eq {z : E} (hz : 0 < ‖z‖) (R : ℝ) (u : Dir) :
    profile (‖z-R • u.val‖^2) = capF R ‖z‖ (1-proj (dir z) u) := by
  unfold capF
  congr 1
  rw [norm_sub_sq_real,inner_smul_right,norm_smul,unit,mul_one,
    Real.norm_eq_abs,sq_abs,proj,dir,real_inner_smul_left]
  field_simp
  ring

def sample (R α β : ℝ) (n z : E) (u : Dir) :=
    profile (‖z-R • u.val‖^2) * weight α β n u

theorem sample_int (R α β : ℝ) (n z : E) : Integrable (sample R α β n z) σ := by
  apply (integ (cont_weight α β n)).bdd_mul
  · exact (meas_profile.comp (Continuous.measurable (f:=fun u : Dir => ‖z-R • u.val‖^2)
      (by fun_prop))).aestronglyMeasurable
  · exact ⟨1,fun u => by rw [Real.norm_eq_abs];exact profile_abs _⟩

theorem sample_sum {R α β : ℝ} (h : GoodWeight α β)
    {n : E} (hn : ‖n‖ = 1) {X : Finset E} (hs : Sep d X) :
    (∑ z ∈ X, ∫ u, sample R α β n z u ∂σ) ≤ area := by
  have hi : ∀ z ∈ X, Integrable (sample R α β n z) σ := fun z _ => sample_int _ _ _ _ z
  rw [← integral_finset_sum X hi,← wt_area hn α β]
  apply integral_mono (integrable_finset_sum X hi) (integ (cont_weight _ _ _))
  intro u
  simp only [sample,← sum_mul]
  exact mul_le_of_le_one_left (weight_nn h hn _) (profile_sum hs _)

theorem sample_eq {R : ℝ} (hR : a ≤ R) (α β : ℝ)
    {n z : E} (hn : ‖n‖ = 1) (hz : 0 < ‖z‖) :
    (∫ u, sample R α β n z u ∂σ) =
    area/(768*a^2*R^3) * (score 1 α β R ‖z‖ (cosine z n) / ‖z‖^3) := by
  have e : ⟪n,dir z⟫ = cosine z n := by
    rw [dir,inner_smul_right,cosine,real_inner_comm n z]
    ring
  simp only [sample,profile_eq hz]
  rw [cap_integral hR hz α β (dir_unit hz) hn,e,den]
  rw [div_mul_div_comm]
  congr 1
  ring

theorem probe_bound {R α β : ℝ} (hR : a ≤ R) (hw : GoodWeight α β)
    {n : E} (hn : ‖n‖ = 1) {X : Finset E} (hs : Sep d X) (hr : ∀ z ∈ X, d ≤ ‖z‖) :
    (∑ z ∈ X, score 1 α β R ‖z‖ (cosine z n) / ‖z‖^3) ≤ 768*a^2*R^3 := by
  have hp := a_pos.trans_le hR
  have ha := a_pos
  have hv := area_pos
  apply (mul_le_mul_iff_of_pos_left (show 0 < area/(768*a^2*R^3) by positivity)).mp
  rw [div_mul_cancel₀ _ (by positivity),mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (sample_sum (R:=R) hw hn hs)
  intro z hz
  exact (sample_eq hR α β hn (d_pos.trans_le (hr z hz))).symm

theorem score_scale {u : ℝ} (hu : 0 < u) (v w R r s : ℝ) :
    score u v w R r s = u * score 1 (v/u) (w/u) R r s := by
  unfold score term
  field_simp
  ring

theorem probe {R u v w : ℝ} (hR : a ≤ R) (hu : 0 < u)
    (hw : GoodWeight (v/u) (w/u)) {n : E} (hn : ‖n‖ = 1)
    {X : Finset E} (hs : Sep d X) (hr : ∀ z ∈ X, d ≤ ‖z‖) :
    (∑ z ∈ X, score u v w R ‖z‖ (cosine z n) / ‖z‖^3) ≤ u*(768*a^2*R^3) := by
  simp only [score_scale hu,mul_div_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (probe_bound hR hw hn hs hr) hu.le

end LJ.Stability.Bond.Refined
end
