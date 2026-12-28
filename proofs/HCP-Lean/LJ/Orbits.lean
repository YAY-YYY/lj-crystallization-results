import LJ.Images

/-! Equivalence of the orbit formulation and the two-coset formulation, allowing a single atom. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 200000


/-- Some full period lattice has at most two nonempty atom orbits.
Taking both representatives equal allows the one-orbit case. -/
def PeriodicAtMostTwo (X : Set E) : Prop :=
  ∃ L : Submodule ℤ E, FullLattice L ∧ (∀ t ∈ L, IsPeriod X t) ∧
    ∃ u ∈ X, ∃ v ∈ X, ∀ x ∈ X, x-u ∈ L ∨ x-v ∈ L

/-- The entire translation group is a full lattice and has exactly two orbits on X. -/
def ExactlyTwo (X : Set E) : Prop :=
  (∃ L : Submodule ℤ E, FullLattice L ∧ (∀ t, IsPeriod X t ↔ t ∈ L)) ∧
    ∃ u ∈ X, ∃ v ∈ X, ¬IsPeriod X (v-u) ∧
      ∀ x ∈ X, IsPeriod X (x-u) ∨ IsPeriod X (x-v)

theorem periodic_iff (X : Set E) : PeriodicAtMostTwo X ↔ IsTwoSite X := by
  constructor
  · rintro ⟨L,l,k,u,hu,v,hv,w⟩
    have member {a x : E} (ha : a ∈ X) (hx : x-a ∈ L) : x ∈ X := by
      simpa using (k _ hx a).mp ha
    have inside {x : E} (hx : x ∈ coset L u ∪ coset L v) : x ∈ X :=
      hx.elim (member hu) (member hv)
    by_cases h : v-u ∈ L
    · apply IsBravais.two_site
      refine ⟨L,u,l,Set.ext fun x => ⟨fun hx => ?_,member hu⟩⟩
      rcases w x hx with r|r
      · exact r
      change x-u ∈ L
      simpa using L.add_mem r h
    exact ⟨L,u,v,l,h,Set.ext fun x => ⟨w x,inside⟩⟩
  rintro ⟨L,u,v,l,_,rfl⟩
  exact ⟨L,l,fun _ ht => shift_both ht u v,u,.inl (show u-u ∈ L by simp),
    v,.inr (show v-v ∈ L by simp),fun _ h => h⟩

theorem OptimalHCP.orbits {a h : ℝ} (p : OptimalHCP a h) {X : Set E} (s : Minimizes X) :
    ExactlyTwo X := by
  obtain ⟨L,u,v,l,d,e⟩ := s.1
  have t := p.primitive s e
  refine ⟨⟨L,l,t⟩,u,?_,v,?_,fun z => d ((t _).mp z),fun x hx => ?_⟩
  · rw [e]
    exact .inl (show u-u ∈ L by simp)
  · rw [e]
    exact .inr (show v-v ∈ L by simp)
  rw [t,t]
  rw [e] at hx
  exact hx

end LJ
end
