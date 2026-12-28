import LJ.FineSlope
import LJ.Locate
import LJ.Curve

/-! Locating the true stationary point, its scale and its interlayer ratio by mean value estimates. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


variable {p : Pos × Pos}

theorem within_J (hp : BestHCP p) : p.2.val^2 ∈ J := by
  obtain ⟨a,b⟩ := (bestHCP_box hp).1
  constructor <;> linarith

theorem mean_J {f d : ℝ → ℝ} (e : ∀ t, 0 < t → HasDerivAt f (d t) t)
    {x y : ℝ} (a : x ∈ J) (b : y ∈ J) :
    ∃ z ∈ J, z ∈ uIcc x y ∧ f x-f y = d z*(x-y) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,⟨u,v⟩,k⟩ := Screen.mvt f d e (J_pos a) h
    exact ⟨z,⟨a.1.trans u.le,v.le.trans b.2⟩,by rw [uIcc_of_le h.le];exact ⟨u.le,v.le⟩,
      by linarith only [k]⟩
  · subst y
    exact ⟨x,a,left_mem_uIcc,by ring⟩
  obtain ⟨z,⟨u,v⟩,k⟩ := Screen.mvt f d e (J_pos b) h
  exact ⟨z,⟨b.1.trans u.le,v.le.trans a.2⟩,by rw [uIcc_of_ge h.le];exact ⟨u.le,v.le⟩,k⟩

theorem Values.distance (a : Values) (hp : BestHCP p) :
    |p.2.val^2-B| ≤ 1/(8*10^10) := by
  obtain ⟨z,i,_,k⟩ := mean_J (d := statD) (fun _ h => stat_deriv h) (within_J hp) B_J
  rw [(bestHCP_stat hp).2,zero_sub] at k
  have e := congrArg (fun x : ℝ => |x|) k
  dsimp only at e
  rw [abs_neg,abs_mul] at e
  have t : 80 ≤ |statD z| := by linarith [neg_slope i,neg_le_abs (statD z)]
  linarith only [e,a.small,mul_le_mul_of_nonneg_right t (abs_nonneg (p.2.val^2-B))]

theorem Values.height (a : Values) (hp : BestHCP p) :
    p.2.val ∈ Icc (81638165246/10^11) (81638165248/10^11) := by
  obtain ⟨l,r⟩ := abs_le.mp (a.distance hp)
  unfold B at l r
  constructor
  · rw [← sq_le_sq₀ (by norm_num) p.2.property.le]; linarith
  rw [← sq_le_sq₀ p.2.property.le (by norm_num)]
  linarith

theorem Values.nearM (a : Values) (hp : BestHCP p) {j : ℕ} (hj : 3 ≤ j)
    {K : ℝ} (h : ∀ x ∈ J, M j 1 x ≤ K) :
    |M j 0 (p.2.val^2)-M j 0 B| ≤ j*K*(1/(8*10^10)) := by
  obtain ⟨z,i,_,k⟩ := mean_J (d := fun x => -((j:ℝ)+(0:ℕ)) * M j (0+1) x)
    (fun _ ht => M_deriv hj 0 ht) (within_J hp) B_J
  rw [k,abs_mul,abs_mul,abs_neg,Nat.cast_zero,add_zero,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (M_nn _ _ (J_pos i))]
  have t := h z i
  exact mul_le_mul (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _))
    (a.distance hp) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((M_nn _ _ (J_pos i)).trans t))

theorem Values.optM (a : Values) (hp : BestHCP p) :
    M 3 0 (p.2.val^2) ∈ Icc (1445896947384/10^11) (1445896947445/10^11) ∧
    M 6 0 (p.2.val^2) ∈ Icc (12139129463145/10^12) (12139129464215/10^12) := by
  have t := abs_le.mp (a.nearM hp le_rfl (fun _ h => (moments_J h).m31))
  have v := abs_le.mp (a.nearM hp (by decide : 3 ≤ 6) (fun _ h => (moments_J h).m61))
  norm_num at t v
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [a.m30.1,a.m30.2,a.m60.1,a.m60.2,t.1,t.2,v.1,v.2]

theorem Values.scale (a : Values) (hp : BestHCP p) :
    p.1.val ∈ Icc (97127385934/10^11) (97127385938/10^11) := by
  obtain ⟨⟨l,r⟩,⟨u,v⟩⟩ := a.optM hp
  have e := bestHCP_moments hp
  have b := M_pos le_rfl (pow_pos p.2.property 2)
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) p.1.property.le
    rw [e,le_div_iff₀ b];linarith
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by norm_num)
  rw [e,div_le_iff₀ b]
  linarith

end LJ.Ewald
end
