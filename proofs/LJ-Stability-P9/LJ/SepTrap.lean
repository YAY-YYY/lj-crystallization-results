import LJ.SepMin

/-! Pass between labelled and unlabelled samples and minimize the confining energy. -/
noncomputable section
namespace LJ.Stability.Bond
open Finset Filter
open scoped Classical RealInnerProductSpace

variable {ι : Type} [Fintype ι]

def bare (f : ι → E) (i j : ι) : ℝ :=
  if i = j then 1 else V ‖f i - f j‖ + 1

theorem trap_image (ε : ℝ) {f : ι → E} (hf : Function.Injective f) :
    trap ε (univ.image f) =
    ((∑ i, ∑ j, bare f i j) - (Fintype.card ι:ℝ)^2)/2 + ε * ∑ i, ‖f i‖^2 := by
  simp only [trap,energy,pairs,row,sum_image hf.injOn,hf.eq_iff]
  have ht (i j : ι) : bare f i j = (if i = j then 0 else V ‖f i - f j‖) + 1 := by
    unfold bare
    split <;> ring
  simp only [ht,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem trial_le_trap (ε : ℝ) {f : ι → E} (hf : Function.Injective f) :
    trial ε f ≤ trap ε (univ.image f) := by
  rw [trap_image ε hf,trial]
  gcongr with i hi j hj
  unfold entry bare
  split
  · exact le_rfl
  · exact wall_le (norm_sub_pos_iff.mpr (hf.ne (by assumption)))

theorem trial_eq_of_neg {ε : ℝ} (he : 0 < ε) {f : ι → E} (hf : trial ε f < 0) :
    Function.Injective f ∧ trial ε f = trap ε (univ.image f) := by
  have inj : Function.Injective f := by
    intro i j e
    by_contra hne
    exact (norm_sub_pos_iff.mp (lt_trans (gap_pos _) (trial_gap he hf hne))) e
  refine ⟨inj,?_⟩
  rw [trap_image ε inj,trial]
  have hb : ∀ i j, entry f i j = bare f i j := by
    intro i j
    unfold entry bare
    split
    · rfl
    · exact wall_exact (trial_gap he hf (by assumption)).le
  simp only [hb]

theorem enumerate {Y : Finset E} (hy : Fintype.card ι = Y.card) :
    ∃ f : ι → E, Function.Injective f ∧ univ.image f = Y := by
  let e : ι ≃ Y := Fintype.equivOfCardEq (hy.trans (Fintype.card_coe Y).symm)
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).property
  · intro h
    refine ⟨e.symm ⟨y,h⟩,mem_univ _,?_⟩
    simp

theorem trial_below (ε : ℝ) (Y : Finset E) (hy : Fintype.card ι = Y.card) :
    ∃ f : ι → E, trial ε f ≤ trap ε Y := by
  obtain ⟨f,hf,rfl⟩ := enumerate hy
  exact ⟨f,trial_le_trap ε hf⟩

theorem exists_min_trap {ε : ℝ} (he : 0 < ε) (X : Finset E) (hx : trap ε X < 0) :
    ∃ Y : Finset E, Y.card = X.card ∧ ∀ Z : Finset E, Z.card = X.card → trap ε Y ≤ trap ε Z := by
  obtain ⟨f,hf⟩ := (continuous_trial (ι:=X) ε).exists_forall_le (trial_tends he)
  have ht (Z : Finset E) (hz : Z.card = X.card) : trial ε f ≤ trap ε Z := by
    obtain ⟨g,hg⟩ := trial_below (ι:=X) ε Z ((Fintype.card_coe X).trans hz.symm)
    exact (hf g).trans hg
  obtain ⟨hi,eq⟩ := trial_eq_of_neg he ((ht X rfl).trans_lt hx)
  refine ⟨univ.image f,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe],?_⟩
  rw [← eq]
  exact ht

theorem small_trap {X : Finset E} {a : ℝ} (h : energy X < a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/10 ∧ trap ε X < a := by
  let c := ∑ x ∈ X, ‖x‖^2
  have hc : 0 ≤ c := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 < (a-energy X)/(c+1) := div_pos (sub_pos.mpr h) (by positivity)
  let ε := min (1/10) ((a-energy X)/(c+1))
  have e : 0 < ε := lt_min (by norm_num) hp
  have he : ε * (c+1) ≤ a-energy X :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ε,e,min_le_left _ _,?_⟩
  change energy X + ε * c < _
  linarith

end LJ.Stability.Bond
end
