import LJ.Price9.Result
/- Review target for the P9 finite-set statement. -/
open Finset
open scoped Classical
noncomputable section

example (X : Finset (EuclideanSpace ℝ (Fin 3))) (hX : X.Nonempty) :
    -(X.card : ℝ) * 8.874620143434042 <
      (∑ x ∈ X, ∑ y ∈ X, if x = y then 0 else
        (1/‖x-y‖^12 - 2/‖x-y‖^6)) / 2 :=
  LJ.Stability.P9.energy_lower_strict hX

example :
    let levels : Set ℝ := {z | ∃ X : Finset (EuclideanSpace ℝ (Fin 3)), X.Nonempty ∧
        z = -((∑ x ∈ X, ∑ y ∈ X, if x = y then 0 else
            (1/‖x-y‖^12 - 2/‖x-y‖^6)) / 2) / X.card}
    BddAbove levels ∧ sSup levels < 8.874620143434042 :=
  ⟨LJ.Stability.P9.stability_levels_bddAbove,
    LJ.Stability.P9.unconditional_upper_bound_explicit⟩

#print axioms LJ.Stability.P9.energy_lower_strict
#print axioms LJ.Stability.P9.stability_levels_bddAbove
#print axioms LJ.Stability.P9.unconditional_upper_bound_explicit
end
