import LJ.Scale

/-! Unlabelled point sets, arbitrary centres and the literal non-self pair potential. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 2400000


/-- The untruncated pair interaction at a positive separation. -/
def lj (r : ℝ) := 1/r^12-2/r^6

/-- The centre itself is excluded from the indexing type. -/
def energyAt (X : Set E) (x : E) :=
  (∑' y : {y // y ∈ X ∧ y ≠ x}, lj (dist y.val x))/2

/-- The point set is an isometric image of a cell, allowing arbitrary choice of origin. -/
def Cell.Presents (C : Cell) (X : Set E) : Prop := ∃ g : E ≃ᵢ E, g '' C.points = X

namespace Cell

variable {C D : Cell} {X : Set E}

theorem presents_self (C : Cell) : C.Presents C.points :=
  ⟨IsometryEquiv.refl _,Set.image_id _⟩

theorem Presents.nonempty (p : C.Presents X) : X.Nonempty := by
  obtain ⟨g,rfl⟩ := p
  exact ⟨g (C.pt origin),C.pt origin,⟨_,rfl⟩,rfl⟩

theorem Presents.iff_isometric (p : C.Presents X) (D : Cell) : C.Congruent D ↔
    ∃ g : E ≃ᵢ E, g '' X = D.points := by
  obtain ⟨g,rfl⟩ := p
  constructor
  · rintro ⟨h,e⟩
    refine ⟨g.symm.trans h,?_⟩
    rw [Set.image_image]
    simpa using e
  rintro ⟨h,e⟩
  exact ⟨g.trans h, by rw [Set.image_image] at e;exact e⟩

theorem Presents.series (p : C.Presents X) {x : E} (hx : x ∈ X) :
    HasSum (fun y : {y // y ∈ X ∧ y ≠ x} => lj (dist y.val x)) (2*C.energy) := by
  obtain ⟨g,hg⟩ := p
  have e : Set.BijOn g C.points X := hg ▸ g.injective.injOn.bijOn_image
  let m : Site ≃ X := (Equiv.ofInjective C.pt C.pt_inj).trans (Set.BijOn.equiv g e)
  obtain ⟨o,ho⟩ := m.surjective ⟨x,hx⟩
  have he : g (C.pt o) = x := congrArg Subtype.val ho
  let f (y : X) := lj (dist y.val x)
  have s : HasSum f (2*C.energy) := by
    rw [← (recenter o |>.trans m).hasSum_iff,C.energy_eq]
    apply (C.pair_summable.hasSum.mul_left 2).congr_fun
    intro i
    change lj (dist (g (C.pt (recenter o i))) x) = 2*C.pair i
    rw [← he,g.dist_eq,recenter_dist,lj,pair,term,term]
    ring
  have t : Function.support f ⊆ {y : X | y.val ≠ x} := by
    intro y hy he
    apply hy
    simp [f,he,lj]
  have u := (hasSum_subtype_iff_of_support_subset t).mpr s
  exact (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ X) (· ≠ x)).hasSum_iff.mp u

theorem Presents.energy (p : C.Presents X) {x : E} (hx : x ∈ X) :
    energyAt X x = C.energy := by rw [energyAt,(p.series hx).tsum_eq];ring

end Cell

end LJ
end
