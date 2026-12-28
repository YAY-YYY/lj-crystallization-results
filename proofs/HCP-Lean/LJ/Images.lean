import LJ.Motif

/-! Isometric invariance of the admissible class and equality of the whole set of minimizers. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 240000


theorem isometry_frame (g : E ≃ᵢ E) :
    ∃ B : E ≃L[ℝ] E, ∀ x, g x = g 0 + B x := by
  let t := g.trans (IsometryEquiv.subRight (g 0))
  have a (x y : E) : t (x+y) = t x + t y := by
    let z := (1/2:ℝ) • (x+y)
    have h : z+z = x+y := by
      rw [show z+z = ((1/2:ℝ) + 1/2) • (x+y) by rw [add_smul]]
      norm_num
    have b := reflect_map g x z
    have c := reflect_map g 0 z
    rw [h,add_sub_cancel_left] at b
    rw [h,sub_zero] at c
    change g (x+y)-g 0 = (g x-g 0)+(g y-g 0)
    rw [c,b]
    abel
  let r : E ≃+ E := { t.toEquiv with map_add' := a }
  refine ⟨r.toRealLinearEquiv t.continuous t.symm.continuous,fun x => ?_⟩
  change g x = g 0 + (g x - g 0)
  abel

theorem Cell.Presents.two_site {C : Cell} {X : Set E} (r : C.Presents X) : IsTwoSite X := by
  obtain ⟨g,rfl⟩ := r
  obtain ⟨R,h⟩ := isometry_frame g
  let D : Cell := ⟨C.B.trans R,R C.d,fun n e => C.disjoint n (R.injective e)⟩
  have p (s : Site) : g (C.pt s) = (IsometryEquiv.addLeft (g 0)) (D.pt s) := by
    rw [h,Cell.pt,Cell.pt,map_add]
    change g 0 + (R (C.lat s.2) + R _) = g 0 + (R (C.lat s.2) + if s.1 then R C.d else 0)
    split <;> simp
  obtain ⟨L,l,t⟩ := lattice_of_frame D.B
  refine ⟨L,g 0,g 0+D.d,l,?_,?_⟩
  · rw [add_sub_cancel_left,t]
    rintro ⟨n,e⟩
    exact D.disjoint n e
  rw [← translate_points D t,Cell.points,Cell.points,← Set.range_comp,← Set.range_comp]
  exact congrArg Set.range (funext p)

theorem IsTwoSite.image {X : Set E} (p : IsTwoSite X) (g : E ≃ᵢ E) :
    IsTwoSite (g '' X) := by
  obtain ⟨C,h,rfl⟩ := p.present
  exact Cell.Presents.two_site (C := C) ⟨h.trans g,by rw [Set.image_image];rfl⟩

/-- This equivalence holds even on the ambient powerset, with no admissibility premise. -/
theorem OptimalHCP.all_sets {a h : ℝ} (p : OptimalHCP a h) (X : Set E) :
    Minimizes X ↔ ∃ g : E ≃ᵢ E, g '' X = HCPSet a h := by
  refine ⟨fun t => (p.classify X t.1).mp t,fun r => ?_⟩
  apply (p.classify X _).mpr r
  obtain ⟨g,e⟩ := r
  have s := (hcp_admissible p.1 p.2.1).1.image g.symm
  rw [← e,Set.image_image] at s
  simpa using s

end LJ
end
