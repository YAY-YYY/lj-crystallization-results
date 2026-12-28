import LJ.PointTheorem
import LJ.Minimum
import LJ.FineValues

/-! The full theorem, including the original outward enclosures and parameter uniqueness under the inequality alone. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 240000


/-- Uniqueness already holds for the weak comparison, with no equality clause or bounds. -/
theorem minimum_unique : ∃! p : ℝ × ℝ, LeastHCP p.1 p.2 := by
  obtain ⟨p,h,_⟩ := two_site_points
  exact ⟨p,h.least,fun q k => least_from_optimal h k⟩

/-- The sharp enclosures hold for every optimal pair. -/
theorem hcp_enclosure {a h : ℝ} (p : OptimalHCP a h) : Enclosure a h :=
  Ewald.values.enclosure p

theorem two_site_hcp_certified :
    ∃! p : ℝ × ℝ, OptimalHCP p.1 p.2 ∧ Enclosure p.1 p.2 := by
  obtain ⟨p,h,u⟩ := two_site_points
  exact ⟨p,⟨h,hcp_enclosure h⟩,fun q k => u q k.1⟩

/-- Theorem 1, with the two intervals from the manuscript as rational numbers.
The admissible sets include Bravais lattices by IsBravais.two_site. -/
theorem theorem_one :
    ∃! p : ℝ × ℝ, (0 < p.1 ∧ 0 < p.2 ∧
      ∀ X : Set E, IsTwoSite X → ∀ x ∈ X,
        Summable (fun y : {y // y ∈ X ∧ y ≠ x} => lj (dist y.val x)) ∧
        energyAt (HCPSet p.1 p.2) 0 ≤ energyAt X x ∧
        (energyAt X x = energyAt (HCPSet p.1 p.2) 0 ↔
          ∃ g : E ≃ᵢ E, g '' X = HCPSet p.1 p.2)) ∧
      p.2 ∈ Icc (816381652103/10^12) (816381652897/10^12) ∧
      energyAt (HCPSet p.1 p.2) 0 ∈
        Icc (-(8611070463120040/10^15)) (-(8611070455762281/10^15)) := by
  obtain ⟨p,h,u⟩ := two_site_points
  exact ⟨p,⟨h,(hcp_enclosure h).manuscript⟩,fun q k => u q k.1⟩

/-- Formulation via the actual set of global minimizers, for any choice of cell and origin. -/
theorem classify_minimizers :
    ∃ p : ℝ × ℝ, (∀ q : ℝ × ℝ, LeastHCP q.1 q.2 ↔ q = p) ∧
      Minimizes (HCPSet p.1 p.2) ∧ Enclosure p.1 p.2 ∧
      ∀ X : Set E, IsTwoSite X →
        (Minimizes X ↔ ∃ g : E ≃ᵢ E, g '' X = HCPSet p.1 p.2) := by
  obtain ⟨p,h,_⟩ := two_site_points
  have t := hcp_admissible h.1 h.2.1
  refine ⟨p,fun q => ⟨fun k => least_from_optimal h k,?_⟩,
    (h.classify _ t.1).mpr ⟨IsometryEquiv.refl _,Set.image_id _⟩,hcp_enclosure h,h.classify⟩
  rintro rfl
  exact h.least

end LJ
end
