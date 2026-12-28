import LJ.SharpTrial
import LJ.Height6659
import LJ.Height6668

/-! Narrow enclosures using the derivative and monotone moment bounds. -/
noncomputable section
namespace LJ
open Set Exact

theorem bestHCP_stat {p : Pos × Pos} (hp : BestHCP p) :
    p.2.val^2 ∈ Icc (502/1000) (728/1000) ∧ stat (p.2.val^2) = 0 := by
  obtain ⟨b,hb,hstat,_,hm⟩ := unique_axial
  suffices p.2.val^2 = b by rw [this];exact ⟨Ioo_subset_Icc_self hb,hstat⟩
  by_contra e
  let g := height ⟨b,lt_trans (by norm_num : (0:ℝ) < 502/1000) hb.1⟩
  have h := hm _ (pow_pos p.2.property 2) e
  rw [axial_hcp] at h
  have hg : (hcp g).optimum = axial b := by rw [← axial_hcp,show g.val^2=b from height_sq _]
  have hle : (H p.1 p.2).energy ≤ axial b :=
    (bestHCP_le hp (hcp g).best g).trans ((hcp g).normalized_energy.trans hg).le
  exact not_le_of_gt h (le_trans ((hcp p.2).optimum_le_scaled p.1) hle)

theorem stat_decr : StrictAntiOn stat (Icc (502/1000) (728/1000)) := by
  have hlo : (0:ℝ) < 502/1000 := by norm_num
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hx => (stat_deriv (hlo.trans_le hx.1)).continuousAt.continuousWithinAt)
  intro x hx
  have he := interior_subset hx
  rw [(stat_deriv (hlo.trans_le he.1)).deriv]
  exact AxialCert.slope _ he

theorem bestHCP_moments {p : Pos × Pos} (hp : BestHCP p) :
    p.1.val^6 = M 6 0 (p.2.val^2) / M 3 0 (p.2.val^2) := by
  rw [bestHCP_scale hp,Cell.best_pow,M_S,M_S]

theorem squeeze_cube {x a b L R : ℝ} (hx : 0 < x) (hb : 0 < b) (e : x^3 = a/b)
    (hr : 0 < R) (ha : L^3*b < a) (hc : a < R^3*b) : L < x ∧ x < R := by
  constructor
  · exact lt_of_pow_lt_pow_left₀ 3 hx.le (e ▸ (lt_div_iff₀ hb).mpr ha)
  exact lt_of_pow_lt_pow_left₀ 3 hr.le (e ▸ (div_lt_iff₀ hb).mpr hc)

set_option maxHeartbeats 1200000 in
theorem bestHCP_box {p : Pos × Pos} (hp : BestHCP p) :
    p.2.val^2 ∈ Icc (6659/10000) (6668/10000) ∧
    p.1.val^2 ∈ Icc (9427/10000) (9441/10000) := by
  obtain ⟨hb,he⟩ := bestHCP_stat hp
  have l30 := bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) loc6659_30
  have l31 := bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) loc6659_31
  have l60 := bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) loc6659_60
  have l61 := bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) loc6659_61
  have r30 := bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) loc6668_30
  have r31 := bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) loc6668_31
  have r60 := bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) loc6668_60
  have r61 := bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) loc6668_61
  have hl := positive_panel (by norm_num) l30.1 l60.2 l31.2 l61.1
    (by norm_num [grid]) (by norm_num [grid,tail])
  have hr := negative_panel (by norm_num) r30.2 r60.1 r31.1 r61.2
    (by norm_num [grid]) (by norm_num [grid,tail]) _ ⟨le_rfl,le_rfl⟩
  have hg : p.2.val^2 ∈ Icc (6659/10000) (6668/10000) := by
    constructor
    · by_contra! h
      have hm := stat_decr hb ⟨by norm_num,by norm_num⟩ h
      linarith
    by_contra! h
    have hm := stat_decr ⟨by norm_num,by norm_num⟩ hb h
    linarith
  have heq : (p.1.val^2)^3 = M 6 0 (p.2.val^2) / M 3 0 (p.2.val^2) := by
    rw [← pow_mul]; exact bestHCP_moments hp
  have hg₁ (j : ℕ) (hj : 3 ≤ j) := M_anti hj 0 (by norm_num : (0:ℝ) < 6659/10000) hg.1
  have hg₂ (j : ℕ) (hj : 3 ≤ j) := M_anti hj 0 (pow_pos p.2.property 2) hg.2
  refine ⟨hg,Ioo_subset_Icc_self (squeeze_cube (pow_pos p.1.property 2)
    (M_pos le_rfl (pow_pos p.2.property 2)) heq (by norm_num) ?_ ?_)⟩
  · refine (mul_le_mul_of_nonneg_left ((hg₁ 3 le_rfl).trans l30.2) (by norm_num)).trans_lt ?_
    exact lt_of_lt_of_le (by norm_num [grid,tail]) (r60.1.trans (hg₂ 6 (by decide)))
  refine ((hg₁ 6 (by decide)).trans l60.2).trans_lt ?_
  exact lt_of_lt_of_le (by norm_num [grid,tail])
    (mul_le_mul_of_nonneg_left (r30.1.trans (hg₂ 3 le_rfl)) (by norm_num))

end LJ
end
