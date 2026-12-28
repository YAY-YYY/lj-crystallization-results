import LJ.Parity

/-! Two primitive, Gauss reduced short translations extracted from counts. -/
noncomputable section
namespace LJ.Cell
open Finset
open scoped RealInnerProductSpace
variable {C : Cell}

theorem Packing.pick (h : C.Packing) (S : Finset Site) {R : ℝ} (hr : R ≤ 1230/1000)
    (hn : 8 + S.card < (C.near R).card) :
    ∃ u : Z3, u ≠ 0 ∧ (false,u) ∉ S ∧ ‖C.lat u‖ ≤ R ∧
      ∀ v : Z3, v ≠ 0 → (false,v) ∉ S → ‖C.lat u‖ ≤ ‖C.lat v‖ := by
  have nsub : ¬ C.near R ⊆ (C.cross ∪ S) := by
    intro he
    have hi := (card_le_card he).trans (card_union_le _ _)
    have := h.cross_card
    omega
  let T := (C.near R).filter (fun s => s.1 = false ∧ s ∉ S)
  have ht : T.Nonempty := by
    by_contra hem
    apply nsub
    intro i hi
    by_cases hx : i ∈ S
    · exact mem_union_right _ hx
    refine mem_union_left _ (mem_filter.mpr ⟨C.near_mono hr hi,?_⟩)
    by_contra he
    exact hem ⟨i,mem_filter.mpr ⟨hi,by simpa using he,hx⟩⟩
  obtain ⟨⟨b,u⟩,hu,hm⟩ := T.exists_min_image C.radius ht
  obtain ⟨hi,hb,hx⟩ := mem_filter.mp hu
  change b = false at hb
  subst b
  obtain ⟨hne,hR⟩ := mem_near.mp hi
  simp only [radius,pt_false] at hR
  refine ⟨u,false_ne.mp hne,hx,hR,?_⟩
  intro v hv hs
  rcases le_total R ‖C.lat v‖ with hv'|hv'
  · exact hR.trans hv'
  have hd : (false,v) ∈ T := mem_filter.mpr
    ⟨mem_near.mpr ⟨false_ne.mpr hv,by simpa [radius] using hv'⟩,rfl,hs⟩
  simpa [radius] using hm _ hd

structure Reduced (C : Cell) (u v : Z3) : Prop where
  u0 : u ≠ 0
  v0 : v ≠ 0
  short : ‖C.lat u‖ ≤ 1080/1000
  next : ‖C.lat v‖ ≤ 1135/1000
  ordered : ‖C.lat u‖ ≤ ‖C.lat v‖
  acute : 0 ≤ ⟪C.lat u,C.lat v⟫
  reduced : 2*⟪C.lat u,C.lat v⟫ ≤ ‖C.lat u‖^2
  shortest : ∀ w : Z3, w ≠ 0 → ‖C.lat u‖ ≤ ‖C.lat w‖
  second : ∀ w : Z3, w ≠ 0 → w ≠ u → w ≠ -u → ‖C.lat v‖ ≤ ‖C.lat w‖

structure Tight (C : Cell) : Prop extends C.Packing where
  nine : 8 < (C.near (1080/1000)).card
  more : 10 < (C.near (1135/1000)).card

theorem Tight.two (h : C.Tight) : ∃ u v, C.Reduced u v := by
  obtain ⟨u,hu,_,hu',hmin⟩ := h.pick ∅ (by norm_num : (1080:ℝ)/1000 ≤ 1230/1000)
    (by simp only [card_empty]; have := h.nine; omega)
  obtain ⟨v,hv,hne,hv',hsec⟩ := h.pick {(false,u),(false,-u)}
    (by norm_num : (1135:ℝ)/1000 ≤ 1230/1000)
    ((Nat.add_le_add_left card_le_two 8).trans_lt h.more)
  simp only [mem_insert,mem_singleton,Prod.mk.injEq,true_and,not_or] at hne hsec
  have hmin : ∀ w, w ≠ 0 → ‖C.lat u‖ ≤ ‖C.lat w‖ := fun w hw => hmin w hw (by simp)
  have hvl : ‖C.lat v‖ < 2*‖C.lat u‖ := by linarith [h.same_sep hu]
  have hsub : ‖C.lat v‖ ≤ ‖C.lat (v-u)‖ := by
    refine hsec _ (sub_ne_zero.mpr hne.1) ⟨?_,?_⟩
    · intro he
      have e : C.lat v = C.lat u + C.lat u := by rw [sub_eq_iff_eq_add.mp he,lat_add]
      rw [e,← two_smul ℝ, norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hvl
      exact lt_irrefl _ hvl
    · intro he
      exact hv (by simpa using sub_eq_iff_eq_add.mp he)
  have hadd : ‖C.lat v‖ ≤ ‖C.lat (v+u)‖ := by
    refine hsec _ (by simpa [add_eq_zero_iff_eq_neg] using hne.2) ⟨?_,?_⟩
    · exact fun he => hv (by simpa using add_right_cancel (show v+u = 0+u by simpa using he))
    · intro he
      have e : C.lat v = -(C.lat u + C.lat u) := by
        rw [eq_sub_of_add_eq he,lat_sub,lat_neg]; abel
      rw [e,norm_neg,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hvl
      exact lt_irrefl _ hvl
  have e₁ := pow_le_pow_left₀ (norm_nonneg _) hsub 2
  have e₂ := pow_le_pow_left₀ (norm_nonneg _) hadd 2
  rw [lat_sub,norm_sub_sq_real,real_inner_comm] at e₁
  rw [lat_add,norm_add_sq_real,real_inner_comm] at e₂
  by_cases he : 0 ≤ ⟪C.lat u,C.lat v⟫
  · exact ⟨u,v,hu,hv,hu',hv',hmin v hv,he,by linarith,hmin,fun w hw a b => hsec w hw ⟨a,b⟩⟩
  refine ⟨u,-v,hu,neg_ne_zero.mpr hv,hu',by simpa using hv',by simpa using hmin v hv,
    ?_,?_,hmin,fun w hw a b => by simpa using hsec w hw ⟨a,b⟩⟩
  · rw [lat_neg,inner_neg_right]; linarith
  rw [lat_neg,inner_neg_right]; linarith

end LJ.Cell
end
