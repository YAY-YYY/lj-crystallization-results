import LJ.Price9.Bound
import LJ.Least

/-!
# Unconditional three-dimensional Lennard–Jones stability

The pair potential is 1/r^12 - 2/r^6. Each unordered pair is counted once.
Every finite nonempty point set in Euclidean three-space is covered.
All decimal constants here denote exact rational numbers.
-/
noncomputable section
namespace LJ.Stability.P9
open Finset Mix
open scoped Classical

/-- One and the same witness works for every finite sample, even the empty set. -/
theorem energy_lower_bound (X : Finset E) :
    -(X.card:ℝ) * Q.boundValue Price9.axis (terms Price9.atoms) ≤ energy X :=
  Price9.certificate.samples X

/-- Strict version for nonempty samples. -/
theorem energy_lower_strict {X : Finset E} (hX : X.Nonempty) :
    -(X.card:ℝ) * 8.874620143434042 < energy X :=
  Price9.certificate.strict Price9.improved hX

theorem stability_levels_bddAbove : BddAbove levels := Price9.certificate.bounded

/-- B is the least constant in a uniform stability inequality. -/
theorem stability_constant_isLeast : IsLeast {b | Stable b} B :=
  least_of_bdd stability_levels_bddAbove

theorem stability_constant_le :
    B ≤ (1774924028686808322153834752203779694327509898611:ℝ) /
        200000000000000000000000000000000000000000000000 :=
  Price9.certificate.upper.trans_eq Price9.price_exact

/-- Main result. -/
theorem unconditional_upper_bound : B < 8.874620143434042 := Price9.bound

/-- Same statement with the space, potential, pair count and supremum explicit. -/
theorem unconditional_upper_bound_explicit :
    sSup {z : ℝ | ∃ X : Finset (EuclideanSpace ℝ (Fin 3)), X.Nonempty ∧
        z = -((∑ x ∈ X, ∑ y ∈ X, if x = y then 0 else
            (1/‖x-y‖^12 - 2/‖x-y‖^6)) / 2) / X.card} < 8.874620143434042 :=
  unconditional_upper_bound

theorem inf_energy_per_particle : sInf densities = -B :=
  inf_eq_of_bdd stability_levels_bddAbove

theorem energy_density_lower_bound : -8.874620143434042 < sInf densities := by
  rw [inf_energy_per_particle]
  exact neg_lt_neg unconditional_upper_bound

/-- The first five-component threshold. -/
theorem blend_bound : B < 8.889568062693125 :=
  unconditional_upper_bound.trans (by norm_num)

theorem bound_20261227 : B < 8.88956806269313 :=
  unconditional_upper_bound.trans (by norm_num)

theorem single_scale_threshold : B < 8.89082348801540 :=
  unconditional_upper_bound.trans (by norm_num)

theorem fifth_round_threshold : B < 8.891112815 :=
  unconditional_upper_bound.trans (by norm_num)

/-- Threshold of the two-tier count proof. -/
theorem crown_bound : B < 8.875054498735 :=
  unconditional_upper_bound.trans (by norm_num)

/-- The originally requested December 26 threshold. -/
theorem bound_20261226 : B < 9.005910672861 :=
  unconditional_upper_bound.trans (by norm_num)

end LJ.Stability.P9
end
