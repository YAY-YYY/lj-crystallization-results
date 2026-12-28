import LJ.Theorem1
import LJ.Orbits

/-! The periodic crystal problem stated via translation orbits, with unconditional equality classification. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 240000


/-- On arbitrary sets, including sets not initially assumed to be periodic. -/
theorem minimizers_exact :
    ∃! p : ℝ × ℝ, LeastHCP p.1 p.2 ∧
      ∀ X : Set E, Minimizes X ↔ ∃ g : E ≃ᵢ E, g '' X = HCPSet p.1 p.2 := by
  obtain ⟨p,h,_⟩ := two_site_points
  exact ⟨p,⟨h.least,h.all_sets⟩,fun q k => least_from_optimal h k.1⟩

/-- Every minimizer really has two orbits for its full group of translations. -/
theorem primitive_minimizer {X : Set E} (s : Minimizes X) : ExactlyTwo X := by
  obtain ⟨_,p,_⟩ := two_site_points
  exact p.orbits s

/-- A period lattice, any one or two representatives, no choice of cell or origin.
All comparisons concern the absolutely convergent, untruncated pair series. -/
theorem arbitrary_periodic :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      ∀ X : Set E, PeriodicAtMostTwo X → ∀ x ∈ X,
        Summable (fun y : {y // y ∈ X ∧ y ≠ x} => lj (dist y.val x)) ∧
        energyAt (HCPSet p.1 p.2) 0 ≤ energyAt X x ∧
        (energyAt X x = energyAt (HCPSet p.1 p.2) 0 ↔
          ∃ g : E ≃ᵢ E, g '' X = HCPSet p.1 p.2) := by
  simp only [periodic_iff]
  exact two_site_points_explicit

/-- The entire isometry orbit of the optimized HCP set consists of admissible minimizers. -/
theorem hcp_minimizers :
    ∃ p : ℝ × ℝ, (∀ q : ℝ × ℝ, LeastHCP q.1 q.2 ↔ q = p) ∧ Enclosure p.1 p.2 ∧
      ExactlyTwo (HCPSet p.1 p.2) ∧
      ∀ X : Set E, Minimizes X ↔ ∃ g : E ≃ᵢ E, g '' X = HCPSet p.1 p.2 := by
  obtain ⟨p,h,_⟩ := two_site_points
  refine ⟨p,fun q => ⟨fun k => least_from_optimal h k,?_⟩,hcp_enclosure h,
    h.orbits ((h.all_sets _).mpr ⟨IsometryEquiv.refl _,Set.image_id _⟩),h.all_sets⟩
  rintro rfl
  exact h.least

end LJ
end
