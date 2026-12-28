import LJ.Crystal

/-!
A statement audit. Only ordinary Mathlib objects occur in the proposition.
The proof must be the existing closed theorem itself, with no change of
normalization, restriction of the domain, or additional hypotheses.
-/
noncomputable section
local notation "Space3" => EuclideanSpace ℝ (Fin 3)

example :
    let full := fun L : Submodule ℤ Space3 =>
      ∃ b : Fin 3 → Space3, LinearIndependent ℝ b ∧
        L = Submodule.span ℤ (Set.range b)
    let allowed := fun X : Set Space3 =>
      ∃ (L : Submodule ℤ Space3) (u v : Space3),
        full L ∧ v - u ∉ L ∧ X = {x | x - u ∈ L} ∪ {x | x - v ∈ L}
    let V := fun r : ℝ => 1 / r ^ 12 - 2 / r ^ 6
    let e := fun (X : Set Space3) (x : Space3) =>
      (∑' y : {y // y ∈ X ∧ y ≠ x}, V (dist y.val x)) / 2
    let layer := fun (a h ε : ℝ) (n : ℤ × ℤ × ℤ) =>
      let i := (n.1 : ℝ) + ε / 3
      let j := (n.2.1 : ℝ) + ε / 3
      (!₂[a * (i + j / 2), a * (Real.sqrt 3 * j / 2),
          a * (h * (2 * n.2.2 + ε))] : Space3)
    let H := fun a h : ℝ => Set.range (layer a h 0) ∪ Set.range (layer a h 1)
    ∃! p : ℝ × ℝ, (0 < p.1 ∧ 0 < p.2 ∧
      ∀ X : Set Space3, allowed X → ∀ x ∈ X,
        Summable (fun y : {y // y ∈ X ∧ y ≠ x} => V (dist y.val x)) ∧
        e (H p.1 p.2) 0 ≤ e X x ∧
        (e X x = e (H p.1 p.2) 0 ↔ ∃ g : Space3 ≃ᵢ Space3, g '' X = H p.1 p.2)) ∧
      p.2 ∈ Set.Icc (816381652103 / 10 ^ 12) (816381652897 / 10 ^ 12) ∧
      e (H p.1 p.2) 0 ∈ Set.Icc (-(8611070463120040 / 10 ^ 15)) (-(8611070455762281 / 10 ^ 15)) :=
  LJ.theorem_one

#print axioms LJ.theorem_one
end
