import LJ.LatticeSets
import LJ.HCP

/-! Equivalence of unlabelled, translated two-site sets and the full cell model. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 2400000


theorem translate_points (C : Cell) {L : Submodule ℤ E} (h : Generates C.B L)
    (u : E) : (IsometryEquiv.addLeft u) '' C.points = coset L u ∪ coset L (u+C.d) := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨b,n⟩,rfl⟩,rfl⟩
    change u+C.pt (b,n)-u ∈ L ∨ u+C.pt (b,n)-(u+C.d) ∈ L
    have q : C.lat n ∈ L := (h _).mpr ⟨n,rfl⟩
    cases b
    · left;simpa using q
    right;simp only [Cell.pt_true]
    rw [show u+(C.lat n+C.d)-(u+C.d) = C.lat n by abel]
    exact q
  change x-u ∈ L ∨ x-(u+C.d) ∈ L → _
  rintro (e|e)
  · obtain ⟨n,g⟩ := (h _).mp e
    refine ⟨_,⟨(false,n),rfl⟩,?_⟩
    change u+C.pt (false,n) = _
    rw [Cell.pt_false,Cell.lat,g];abel
  obtain ⟨n,g⟩ := (h _).mp e
  refine ⟨_,⟨(true,n),rfl⟩,?_⟩
  change u+C.pt (true,n) = _
  rw [Cell.pt_true,Cell.lat,g];abel

theorem Cell.two_site (C : Cell) : IsTwoSite C.points := by
  obtain ⟨L,t,h⟩ := lattice_of_frame C.B
  refine ⟨L,0,C.d,t,?_,?_⟩
  · rw [sub_zero,h]
    rintro ⟨n,g⟩
    exact C.disjoint n g
  have f : ((IsometryEquiv.addLeft (0:E)) : E → E) = id := by
    funext v
    exact zero_add v
  simpa only [f,image_id,zero_add] using translate_points C h 0

theorem IsTwoSite.present {X : Set E} (h : IsTwoSite X) : ∃ C : Cell, C.Presents X := by
  obtain ⟨L,u,v,l,a,rfl⟩ := h
  obtain ⟨B,g⟩ := l.generates
  let C : Cell := ⟨B,v-u,fun n e => a ((g _).mpr ⟨n,e⟩)⟩
  refine ⟨C,IsometryEquiv.addLeft u,?_⟩
  rw [translate_points C g]
  rw [show u+C.d=v by change u+(v-u)=v;abel]

/-- In this formulation the comparison is required for every actual atom, and includes convergence. -/
def SetWins (a h : Pos) : Prop :=
  ∀ X : Set E, IsTwoSite X → ∀ x ∈ X,
    Summable (fun y : {y // y ∈ X ∧ y ≠ x} => lj (dist y.val x)) ∧
    energyAt (H a h).points 0 ≤ energyAt X x ∧
    (energyAt X x = energyAt (H a h).points 0 ↔ ∃ g : E ≃ᵢ E, g '' X = (H a h).points)

theorem Cell.at_zero (C : Cell) : energyAt C.points 0 = C.energy :=
  C.presents_self.energy ⟨origin,C.pt_origin⟩

theorem set_wins_iff (a h : Pos) : SetWins a h ↔ Wins a h := by
  constructor
  · intro w C
    have b := (w C.points C.two_site 0 ⟨origin,C.pt_origin⟩).2
    rw [Cell.at_zero,Cell.at_zero] at b
    exact b
  intro w X t x hx
  obtain ⟨C,r⟩ := t.present
  refine ⟨(r.series hx).summable,?_⟩
  rw [Cell.at_zero,r.energy hx,← r.iff_isometric]
  exact w C

theorem set_result (h : TwoSiteHCP) : ∃! p : Pos × Pos, SetWins p.1 p.2 := by
  simp only [set_wins_iff]
  exact h

end LJ
end
