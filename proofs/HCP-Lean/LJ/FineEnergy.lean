import LJ.FineLocation

/-! The axial energy changes only to second order between the trial point and the stationary point. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


variable {p : Pos × Pos} {z : ℝ}

theorem Values.trial (a : Values) :
    -(8611070459381/10^12) < axial B ∧ axial B < -(8611070459354/10^12) := by
  rw [axial_gt_iff B_pos,axial_lt_iff B_pos]
  constructor
  · exact (pow_le_pow_left₀ (M_nn _ _ B_pos) a.m30.2 2).trans_lt
      (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left a.m60.1 (by norm_num)))
  exact (mul_le_mul_of_nonneg_left a.m60.2 (by norm_num)).trans_lt
    (lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) a.m30.1 2))

theorem Values.in_between (a : Values) (hp : BestHCP p) (h : z ∈ uIcc (p.2.val^2) B) :
    M 3 0 z ≤ 15 ∧ 10 ≤ M 6 0 z ∧ |stat z| ≤ 1/10^9 := by
  have b := (bestHCP_stat hp).1
  have d : B ∈ Icc (502/1000) (728/1000) := by norm_num [B]
  have m := uIcc_subset_Icc b d h
  have t : 0 < z := by linarith [m.1]
  have g := (bestHCP_stat hp).2
  obtain ⟨f,e⟩ := abs_le.mp a.small
  obtain ⟨u,v⟩ := a.optM hp
  have y := pow_pos p.2.property 2
  rw [abs_le]
  rcases mem_uIcc.mp h with l|l
  · refine ⟨(M_anti le_rfl 0 y l.1).trans (u.2.trans (by norm_num)),?_,?_⟩
    · exact (show (10:ℝ) ≤ 1213912946367/10^11 by norm_num).trans
        (a.m60.1.trans (M_anti (by decide) _ t l.2))
    constructor <;> linarith only [g,f,stat_decr.antitoneOn b m l.1,stat_decr.antitoneOn m d l.2]
  refine ⟨(M_anti le_rfl 0 B_pos l.1).trans (a.m30.2.trans (by norm_num)),?_,?_⟩
  · exact (show (10:ℝ) ≤ 12139129463145/10^12 by norm_num).trans
      (v.1.trans (M_anti (by decide) _ t l.2))
  constructor <;> linarith only [g,e,stat_decr.antitoneOn d m l.1,stat_decr.antitoneOn m b l.2]

theorem Values.flat (a : Values) (hp : BestHCP p) :
    |axial (p.2.val^2)-axial B| ≤ 1/10^19 := by
  have d (x : ℝ) (h : 0 < x) := axial_deriv h
  obtain ⟨z,i,h,s⟩ := mean_J d (within_J hp) B_J
  obtain ⟨l,r,v⟩ := a.in_between hp h
  have y : 3*M 3 0 z/(M 6 0 z)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [l,pow_le_pow_left₀ (by norm_num) r 2]
  rw [s,abs_mul,abs_mul,abs_neg,abs_of_nonneg
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (M_nn 3 0 (J_pos i))) (sq_nonneg _))]
  have e := mul_le_mul y v (abs_nonneg _) zero_le_one
  exact (mul_le_mul e (a.distance hp) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem Values.energy (a : Values) (hp : BestHCP p) :
    (H p.1 p.2).energy ∈ Icc (-(861107045939/10^11)) (-(861107045935/10^11)) := by
  have v : (H p.1 p.2).energy = axial (p.2.val^2) := by
    rw [H,bestHCP_scale hp,axial_hcp]
    exact Cell.normalized_energy _
  rw [v]
  obtain ⟨l,r⟩ := abs_le.mp (a.flat hp)
  constructor <;> linarith only [l,r,a.trial.1,a.trial.2]

end LJ.Ewald
end
