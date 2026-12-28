import LJ.Model

/-! The root of the lattice sum may be any atom. Ambient isometries preserve energy. -/

noncomputable section
namespace LJ
namespace Cell
variable (C D : Cell)

/-- A permutation of the labels carrying the origin to the chosen center. -/
def recenter (o : Site) : Equiv.Perm Site where
  toFun s := if o.1 then (!s.1, o.2 - s.2) else (s.1, s.2 + o.2)
  invFun s := if o.1 then (!s.1, o.2 - s.2) else (s.1, s.2 - o.2)
  left_inv := by
    rcases o with ⟨_|_,m⟩ <;> rintro ⟨a,n⟩ <;> simp
  right_inv := by
    rcases o with ⟨_|_,m⟩ <;> rintro ⟨a,n⟩ <;> simp

theorem recenter_dist (o s : Site) :
    dist (C.pt (recenter o s)) (C.pt o) = C.radius s := by
  rcases o with ⟨_|_,m⟩ <;> rcases s with ⟨_|_,n⟩ <;>
    simp [recenter, dist_eq_norm_sub, radius]
  all_goals
    first
    | solve | congr 1; abel
    | solve | rw [← norm_neg (C.lat n + C.d)]; congr 1; abel

theorem S_center (p : ℕ) (o : Site) :
    (∑' s, 1 / dist (C.pt s) (C.pt o) ^ p) = C.S p := by
  rw [← (recenter o).tsum_eq]
  simp_rw [recenter_dist]
  rfl

def Congruent : Prop := ∃ g : E ≃ᵢ E, g '' C.points = D.points

theorem Congruent.iff_relabel : C.Congruent D ↔
    ∃ (g : E ≃ᵢ E) (e : Equiv.Perm Site), ∀ s, D.pt (e s) = g (C.pt s) := by
  constructor
  · rintro ⟨g, hg⟩
    have h : Set.BijOn g C.points D.points := hg ▸ g.injective.injOn.bijOn_image
    let f : Site ≃ C.points := Equiv.ofInjective _ C.pt_inj
    let j : Site ≃ D.points := Equiv.ofInjective _ D.pt_inj
    let k := Set.BijOn.equiv g h
    refine ⟨g, (f.trans k).trans j.symm, fun s => ?_⟩
    exact congrArg Subtype.val (j.apply_symm_apply (k (f s)))
  · rintro ⟨g, e, he⟩
    refine ⟨g, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨e s, he s⟩
    · rintro _ ⟨s,rfl⟩
      exact ⟨C.pt (e.symm s), ⟨_,rfl⟩, by rw [← he, e.apply_symm_apply]⟩

@[refl] theorem Congruent.refl : C.Congruent C := ⟨IsometryEquiv.refl _, Set.image_id _⟩

variable {C D}
@[symm] theorem Congruent.symm (h : C.Congruent D) : D.Congruent C := by
  obtain ⟨g,h⟩ := h
  refine ⟨g.symm, ?_⟩
  rw [← h, Set.image_image]
  simp

theorem Congruent.trans {F : Cell} (h : C.Congruent D) (h' : D.Congruent F) :
    C.Congruent F := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨f,hf⟩ := h'
  refine ⟨g.trans f, ?_⟩
  rw [← hf, ← hg, Set.image_image]
  rfl

theorem Congruent.S_eq (h : C.Congruent D) (p : ℕ) : C.S p = D.S p := by
  obtain ⟨g, e, he⟩ := (Congruent.iff_relabel C D).mp h
  rw [← D.S_center p (e origin), ← e.tsum_eq]
  simp_rw [he, IsometryEquiv.dist_eq, pt_origin, dist_zero_right]
  rfl

theorem Congruent.energy_eq (h : C.Congruent D) : C.energy = D.energy := by
  rw [energy, energy, h.S_eq, h.S_eq]

end Cell
end LJ
end
