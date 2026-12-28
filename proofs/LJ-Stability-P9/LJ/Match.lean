import LJ.Modes

namespace LJ.Tri
open Finset

def each (n : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range (n+1)).all f

theorem each_spec {n : ℕ} {f : ℕ → Bool} :
    each n f = true ↔ ∀ i, i ≤ n → f i = true := by
  simp [each,List.all_eq_true,Nat.lt_succ_iff]

namespace Data
variable (A : Data)

def colEq (i j : ℕ) :=
  each A.L (fun t => A.grid.coeff i j t == A.transform i j t)
def rowEq (i : ℕ) := each A.grid.size (A.colEq i)

theorem matches_of_rows (h : ∀ i, i ≤ A.grid.size → A.rowEq i = true) :
    A.Matches := by
  intro i j hi hj t ht
  exact beq_iff_eq.mp (each_spec.mp (each_spec.mp (h i hi) j hj) t ht)

end Data
end LJ.Tri
