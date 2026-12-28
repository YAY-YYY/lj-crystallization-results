import LJ.Moments

/-! Stationarity of the optimized energy as a function of b = h². -/
noncomputable section
namespace LJ
open Set

def axial (b : ℝ) := -(M 3 0 b)^2 / (2*M 6 0 b)
def stat (b : ℝ) := M 6 1 b * M 3 0 b - M 3 1 b * M 6 0 b
def statD (b : ℝ) := 4*M 3 2 b*M 6 0 b - 7*M 6 2 b*M 3 0 b + 3*M 3 1 b*M 6 1 b

theorem axial_hcp (h : Pos) : axial (h.val^2) = (hcp h).optimum := by
  rw [axial, M_S, M_S]
  rfl

theorem stat_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt stat (statD x) x := by
  have d := ((M_deriv (j := 6) (by decide) 1 hx).mul (M_deriv (j := 3) le_rfl 0 hx)).sub
    ((M_deriv (j := 3) le_rfl 1 hx).mul (M_deriv (j := 6) (by decide) 0 hx))
  unfold stat statD
  convert d using 1
  norm_num
  ring

theorem axial_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt axial (-(3*M 3 0 x/(M 6 0 x)^2) * stat x) x := by
  have h6 := M_pos (j := 6) (by decide) hx
  have d := ((M_deriv (j := 3) le_rfl 0 hx).pow 2).neg.div
    ((M_deriv (j := 6) (by decide) 0 hx).const_mul 2) (by positivity)
  unfold axial stat
  convert d using 1
  norm_num
  field_simp
  ring

theorem axial_gt_iff {x T : ℝ} (hx : 0 < x) :
    -T < axial x ↔ M 3 0 x ^ 2 < 2*T*M 6 0 x := by
  have h6 := M_pos (j := 6) (by decide) hx
  rw [axial, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem axial_lt_iff {x T : ℝ} (hx : 0 < x) :
    axial x < -T ↔ 2*T*M 6 0 x < M 3 0 x ^ 2 := by
  have h6 := M_pos (j := 6) (by decide) hx
  rw [axial, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

def On (P : ℝ → Prop) (l r : ℝ) := ∀ x ∈ Icc l r, P x
theorem On.join {P : ℝ → Prop} {l m r : ℝ} (a : On P l m) (b : On P m r) :
    On P l r := by
  intro x hx
  rcases le_total x m with h|h
  · exact a x ⟨hx.1,h⟩
  · exact b x ⟨h,hx.2⟩

theorem axial_min {l r u x₀ T : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hru : r ≤ u)
    (hxl : l ≤ x₀) (hxu : x₀ ≤ u) (trial : axial x₀ < -T)
    (left : ∀ x, 0 < x → x ≤ l → -T < axial x)
    (right : ∀ x, u ≤ x → -T < axial x)
    (hfl : 0 < stat l) (hfr : stat r < 0)
    (slope : On (fun x => statD x < 0) l r)
    (outer : On (fun x => stat x < 0) r u) :
    ∃ b ∈ Ioo l r, stat b = 0 ∧ axial b ≤ axial x₀ ∧
      ∀ x, 0 < x → x ≠ b → axial b < axial x := by
  have hc : ContinuousOn stat (Icc l r) := fun x hx =>
    (stat_deriv (hl.trans_le hx.1)).continuousAt.continuousWithinAt
  have hm : StrictAntiOn stat (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro x hx
    have he := interior_subset hx
    rw [(stat_deriv (hl.trans_le he.1)).deriv]
    exact slope _ he
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' hlr hc (show 0 ∈ Icc (stat r) (stat l)
    from ⟨hfr.le, hfl.le⟩)
  have hb' : b ∈ Ioo l r := ⟨lt_of_le_of_ne hb.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hb.2 (by rintro rfl; linarith)⟩
  have bp : 0 < b := hl.trans_le hb.1
  have bu := hb.2.trans hru
  have fac (x : ℝ) (hx : 0 < x) : 0 < 3*M 3 0 x/(M 6 0 x)^2 := by
    have := M_pos (j := 3) le_rfl hx
    have := M_pos (j := 6) (by decide) hx
    positivity
  have dec : StrictAntiOn axial (Icc l b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x hx => (axial_deriv (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    have xp := hl.trans hx.1
    have hf := hm (show x ∈ Icc l r from ⟨hx.1.le,hx.2.le.trans hb.2⟩) hb hx.2
    rw [(axial_deriv xp).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (fac x xp)) (hfb ▸ hf)
  have inc : StrictMonoOn axial (Icc b u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (axial_deriv (bp.trans_le hx.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    have xp := bp.trans hx.1
    have hf : stat x < 0 := by
      rcases le_total x r with h|h
      · rw [← hfb]
        exact hm hb ⟨hb.1.trans hx.1.le,h⟩ hx.1
      · exact outer x ⟨h,hx.2.le⟩
    rw [(axial_deriv xp).deriv]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (fac x xp)) hf
  have within (x : ℝ) (h : x ∈ Icc l u) (he : x ≠ b) : axial b < axial x := by
    rcases lt_or_gt_of_ne he with hx|hx
    · exact dec ⟨h.1,hx.le⟩ ⟨hb.1,le_rfl⟩ hx
    · exact inc ⟨le_rfl,bu⟩ ⟨hx.le,h.2⟩ hx
  have opt : axial b ≤ axial x₀ := by
    by_cases e : x₀ = b
    · rw [e]
    exact (within x₀ ⟨hxl,hxu⟩ e).le
  refine ⟨b,hb',hfb,opt,fun x hx he => ?_⟩
  rcases le_total x l with h|h
  · exact opt.trans_lt (trial.trans (left x hx h))
  rcases le_total u x with h'|h'
  · exact opt.trans_lt (trial.trans (right x h'))
  exact within x ⟨h,h'⟩ he

end LJ
end
