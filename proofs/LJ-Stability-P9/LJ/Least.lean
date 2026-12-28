import LJ.Finite

/-! Equivalence with the best constant in a uniform lower bound for all finite
samples, and with the infimum of the energy per particle. -/
noncomputable section
namespace LJ.Stability
open Finset

def Stable (b : ℝ) : Prop := ∀ X : Finset E, -(X.card:ℝ)*b ≤ energy X
def densities : Set ℝ := {z | ∃ X : Finset E, X.Nonempty ∧ z = energy X / X.card}

theorem stable_of_bdd (h : BddAbove levels) : Stable B := by
  intro X
  rcases X.eq_empty_or_nonempty with e | hn
  · simp [e,energy,pairs]
  have ha : -energy X / X.card ∈ levels := ⟨X,hn,rfl⟩
  have he : -energy X / X.card ≤ B := le_csSup h ha
  rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn))] at he
  linarith

theorem least_of_bdd (h : BddAbove levels) : IsLeast {b | Stable b} B :=
  ⟨stable_of_bdd h, fun _ hb => stability_le hb⟩

theorem densities_nonempty : densities.Nonempty := by
  exact ⟨_,{0},singleton_nonempty _,rfl⟩

theorem densities_lower {b : ℝ} (h : Stable b) : ∀ z ∈ densities, -b ≤ z := by
  rintro _ ⟨X,hn,rfl⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn))]
  linarith [h X]

theorem inf_eq_of_bdd (h : BddAbove levels) : sInf densities = -B := by
  have hl := densities_lower (stable_of_bdd h)
  refine le_antisymm ?_ (le_csInf densities_nonempty hl)
  have hb : BddBelow densities := ⟨-B,hl⟩
  apply le_neg.mpr
  apply csSup_le levels_nonempty
  rintro _ ⟨X,hn,rfl⟩
  rw [neg_div]
  exact neg_le_neg (csInf_le hb (show energy X / X.card ∈ densities from ⟨X,hn,rfl⟩))

end LJ.Stability
end
