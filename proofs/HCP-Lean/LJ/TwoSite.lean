import LJ.Global
import LJ.Grid

/-!
# Uniqueness of the optimal two-site Lennard–Jones crystal

All three real parameter regions are certified below. The statement has no
hypothesis about a cutoff, a lattice shape, a primitive basis, or a numerical solver.
The parameter h is the separation of consecutive layers in units of the planar edge.
-/

namespace LJ

theorem screen_covered : Screen.Covered :=
  ⟨Screen.region28, Screen.region19, Screen.region0⟩

/-- Every global minimizer agrees with the optimized HCP crystal up to a Euclidean
isometry. The pair of positive HCP parameters is unique. -/
theorem two_site_hcp : TwoSiteHCP := screen_covered.unique

/-- The same conclusion stated with its quantifiers and equality criterion visible. -/
theorem two_site_hcp_explicit :
    ∃! p : Pos × Pos, ∀ C : Cell,
      (H p.1 p.2).energy ≤ C.energy ∧
      (C.energy = (H p.1 p.2).energy ↔
        ∃ g : E ≃ᵢ E, g '' C.points = (H p.1 p.2).points) :=
  two_site_hcp

end LJ
