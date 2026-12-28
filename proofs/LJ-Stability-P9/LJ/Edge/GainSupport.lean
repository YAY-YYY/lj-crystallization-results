import LJ.Edge.Circle

/-! The strict support and the first two moments of the Blichfeldt deficit. -/
noncomputable section
namespace LJ.Edge.Gain

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

def D := d^2/2

theorem D_pos : 0 < D := half_pos (pow_pos d_pos 2)

def active (X : Finset E) (v : E) := X.filter fun z => ‖z-v‖^2 < D

def deficit (X : Finset E) (v : E) := 1 - ∑ z ∈ X, wt (‖z-v‖^2)

def moment (A : Finset E) (v : E) : E := ∑ z ∈ A, (z-v)
def second (A : Finset E) (v : E) : ℝ := ∑ z ∈ A, ‖z-v‖^2

variable {X : Finset E} {v w : E}

theorem active_sub (X : Finset E) (v : E) : active X v ⊆ X := filter_subset _ _

theorem deficit_nn (hs : Sep d X) (v : E) : 0 ≤ deficit X v :=
  sub_nonneg.mpr (wt_sum hs v)

theorem wt_D (u : ℝ) : D*wt u = max 0 (D-u) := by
  rw [wt,mul_max_of_nonneg _ _ D_pos.le,mul_zero,mul_sub,mul_one]
  suffices D * (2*u/d^2) = u by rw [this]
  have hd := d_pos
  unfold D
  field_simp
  ring

theorem deficit_eq (X : Finset E) (v : E) :
    D * deficit X v = second (active X v) v - (((active X v).card:ℝ)-1)*D := by
  rw [deficit,mul_sub,mul_one,mul_sum]
  simp only [wt_D]
  rw [← sum_subset (active_sub X v) (by
    intro z hz hz'
    exact max_eq_left (sub_nonpos.mpr (le_of_not_gt (fun h => hz' (mem_filter.mpr ⟨hz,h⟩)))))]
  have he : (∑ z ∈ active X v, max 0 (D-‖z-v‖^2)) = ∑ z ∈ active X v, (D-‖z-v‖^2) :=
    sum_congr rfl (fun _ hz => max_eq_right (sub_nonneg.mpr (mem_filter.mp hz).2.le))
  rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,second]
  ring

theorem deficit_of_zero (hz : (active X v).card = 0) : deficit X v = 1 := by
  apply mul_left_cancel₀ D_pos.ne'
  rw [deficit_eq,card_eq_zero.mp hz]
  simp [second]

theorem moment_le (hs : Sep d X) (v : E) :
    ‖moment (active X v) v‖^2 ≤ (active X v).card * (D * deficit X v) := by
  have hp := Bond.pair_lower (Bond.sep_sub hs (active_sub X v))
  rw [Bond.pair_sq _ v] at hp
  rw [deficit_eq,moment,second,D]
  linarith only [hp]

theorem active_inner (hs : Sep d X) {y z : E} (hy : y ∈ active X v)
    (hz : z ∈ active X v) (hne : y ≠ z) : ⟪y-v,z-v⟫ < 0 := by
  obtain ⟨hy,ha⟩ := mem_filter.mp hy
  obtain ⟨hz,hb⟩ := mem_filter.mp hz
  have hd := pow_le_pow_left₀ d_pos.le (hs y hy z hz hne) 2
  rw [← sub_sub_sub_cancel_right y z v,norm_sub_sq_real] at hd
  unfold D at ha hb
  linarith only [ha,hb,hd]

/-- Strictly obtuse vectors are affinely independent. A relation whose
coefficients sum to zero cannot have both positive and negative parts. -/
theorem obtuse_indep {ι : Type} [Fintype ι] {f : ι → E}
    (hf : ∀ i j, i ≠ j → ⟪f i,f j⟫ < 0) :
    LinearIndependent ℝ (fun i => ((1:ℝ),f i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have h₀ := congrArg Prod.fst hg
  rw [Prod.fst_sum] at h₀
  change ∑ j, g j * (1:ℝ) = 0 at h₀
  simp only [mul_one] at h₀
  have h₁ := congrArg Prod.snd hg
  rw [Prod.snd_sum] at h₁
  change ∑ j, g j • f j = 0 at h₁
  suffices h : ∀ j, g j ≤ 0 from
    (sum_eq_zero_iff_of_nonpos fun j _ => h j).mp h₀ i (mem_univ _)
  intro j
  by_contra! hj
  have hneg : ∃ k, g k < 0 := by
    by_contra! hpos
    exact hj.ne' ((sum_eq_zero_iff_of_nonneg fun k _ => hpos k).mp h₀ j (mem_univ _))
  obtain ⟨k,hk⟩ := hneg
  let P := univ.filter fun i => 0 < g i
  let N := univ.filter fun i => ¬0 < g i
  let u := ∑ i ∈ P, g i • f i
  let v := ∑ i ∈ N, g i • f i
  have huv : u+v = 0 := (sum_filter_add_sum_filter_not univ (fun i => 0 < g i)
    (fun i => g i • f i)).trans h₁
  have hpos : 0 < ⟪u,v⟫ := by
    unfold u v
    rw [sum_inner]
    refine sum_pos ?_ ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [real_inner_smul_left,inner_sum]
    apply mul_pos hi'
    apply sum_pos'
    · intro l hl
      have hl' := (mem_filter.mp hl).2
      have hne : i ≠ l := fun e => hl' (e ▸ hi')
      rw [real_inner_smul_right]
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hl') (hf i l hne).le
    · refine ⟨k,mem_filter.mpr ⟨mem_univ _,not_lt.mpr hk.le⟩,?_⟩
      rw [real_inner_smul_right]
      exact mul_pos_of_neg_of_neg hk (hf i k (fun e => (not_le.mpr hk) (e ▸ hi'.le)))
  have he : ⟪u,u+v⟫ = 0 := by rw [huv,inner_zero_right]
  rw [inner_add_right,real_inner_self_eq_norm_sq] at he
  linarith only [he,hpos,sq_nonneg ‖u‖]

theorem active_card (hs : Sep d X) (v : E) : (active X v).card ≤ 4 := by
  let f : active X v → E := fun z => z.val-v
  have h := obtuse_indep (f:=f) fun i j hne =>
    active_inner hs i.property j.property (fun e => hne (Subtype.ext e))
  have hcard := h.fintype_card_le_finrank
  rw [Fintype.card_coe,Module.finrank_prod,Module.finrank_self] at hcard
  simpa [LJ.E,finrank_euclideanSpace_fin] using hcard

end LJ.Edge.Gain
end
