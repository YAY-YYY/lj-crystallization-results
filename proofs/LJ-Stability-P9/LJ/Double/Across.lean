import LJ.Double.Oriented

/-! A bound on the entire sum of corners. Its right hand side can charge
a pair different from the two initial vertices of a corner. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace


def Across (U : Budget) : Prop :=
  ∀ X, Sep d X → (∑ x ∈ X, cone U.side X x) ≤ pairs X U.charge

def plusRepair (U : Budget) (a b : ℕ) : Budget :=
  { U with charge := fun t => U.charge t + 10^30 * repair a b t }

variable {X : Finset E} {o : Offer} {n k a b : ℕ} {zs : List Step} {U V : Budget}

theorem pairs_add (X : Finset E) (f g : ℝ → ℝ) :
    pairs X (fun t => f t + g t) = pairs X f + pairs X g := by
  simp only [pairs,row,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split <;> simp

theorem pairs_smul (X : Finset E) (f : ℝ → ℝ) (s : ℝ) :
    pairs X (fun t => s * f t) = s * pairs X f := by
  simp only [pairs,row,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split <;> simp

theorem Permit.across (h : Permit o n k a b zs) :
    Across (plusRepair (o.budget relief) a b) := by
  intro X hs
  have hp := sum_le_sum fun x hx => sum_le_sum fun y hy => h.edge hs hx hy
  have eq : (∑ x ∈ X, ∑ y ∈ X, loss X o y x) = ∑ x ∈ X, ∑ y ∈ X, loss X o x y :=
    sum_comm
  simp only [sum_add_distrib,← mul_sum,← sum_div] at hp
  rw [eq,add_self_div_two] at hp
  unfold plusRepair
  dsimp only
  rw [pairs_add,pairs_smul]
  exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h.error_bound hs) (by norm_num)))

theorem Across.add (h : Across U) (k : Across V) : Across (U.add V) := by
  intro X hs
  have hh := add_le_add (h X hs) (k X hs)
  simp only [Budget.add,pairs_add]
  refine le_trans (le_of_eq ?_) hh
  simp only [cone,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  unfold corner
  split <;> simp

theorem Across.extend (h : Across U) (hv : U.side = V.side)
    (hc : ∀ t, U.charge t ≤ V.charge t) : Across V := by
  intro X hs
  rw [← hv]
  refine (h X hs).trans (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_)
  split
  · exact le_rfl
  exact hc _

theorem Across.combine {a b c f : ℕ} (h : Across (plusRepair U a b))
    (k : Across (plusRepair V c f)) :
    Across (plusRepair (U.add V) (a+c) (b+f)) := by
  refine Across.extend (h.add k) ?_ ?_
  · rfl
  intro t
  apply le_of_eq
  simp only [plusRepair,Budget.add,repair,allowance,Nat.cast_add]
  ring

end LJ.Double
end
