import LJ.FarPair
import LJ.FarTail

/-! Decoupling the far layers into two functions of just one gap and one planar offset. -/
noncomputable section
namespace LJ
open Filter Finset Real Theta

namespace Plane

def center (P : Plane) := P.sum 0 0 0 / 2
def near (P : Plane) (A : Cap) := P.sum (-A.X P) (-A.Y P) A.g
def far (P : Plane) (f : ℝ → ℝ) (c : ℝ) (A : Cap) :=
  π/P.area * (f (2*A.g) + c*cTail/A.g^4)

def side (P : Plane) (f : ℝ → ℝ) (c : ℝ) (A : Cap) := P.center + P.near A - P.far f c A

def Fits (P : Plane) (A : Cap) : Prop :=
  Summable (P.item 0 0 0) ∧ Summable (P.item (-A.X P) (-A.Y P) A.g)

theorem cap_neg (P : Plane) (A : Cap) (r : Bool) :
    P.item (A.vec P r 0) (A.vec P r 1) (A.vec P r 2) =
      if A.flip then P.item (-A.X P) (-A.Y P) A.g
      else (P.item (-A.X P) (-A.Y P) A.g) ∘ (Equiv.neg Row) := by
  funext w
  rw [Cap.vec,xyz₀,xyz₁,xyz₂]
  by_cases h : A.flip = true
  · simp [h,item,sgn,mul_pow,apply_ite (fun x : ℝ => x^2)]
  rw [if_neg h, Function.comp_apply,Equiv.neg_apply,Plane.item_neg,neg_neg]
  simp [sgn,h,item]

end Plane

namespace Stack
variable (S : Stack)

theorem shift_zero : S.shift 0 = 0 := by norm_num [shift]
theorem shift_one : S.shift 1 = S.A.vec S.P false := by norm_num [shift]
theorem shift_neg : S.shift (-1) = S.B.vec S.P true := by
  norm_num [shift,period]

theorem zeroth : S.layerSum 0 = 2*S.P.center := by
  simp only [layerSum,layerTerm_eq,shift_zero,PiLp.zero_apply,Plane.center,Plane.sum]
  ring

theorem cap_sum (k : ℤ) (A : Cap) (r : Bool) (h : S.shift k = A.vec S.P r) :
    S.layerSum k = S.P.near A := by
  unfold layerSum
  simp_rw [layerTerm_eq,h,S.P.cap_neg A r]
  unfold Plane.near Plane.sum
  split
  · rfl
  exact (Equiv.neg Row).tsum_eq _

variable {S} {C : Cell}

theorem Represents.fits (h : S.Represents C) (k : ℤ) (A : Cap) (r : Bool)
    (he : S.shift k = A.vec S.P r) : S.P.Fits A := by
  refine ⟨by simpa [shift_zero] using h.atLayer 0,?_⟩
  have hi := h.atLayer k
  rw [he, S.P.cap_neg] at hi
  split at hi
  · exact hi
  exact (Equiv.neg Row).summable_iff.mp hi

def pairSum (S : Stack) (n : ℕ) := S.layerSum n + S.layerSum (-(n:ℤ))

theorem int_pair (f : ℤ → ℝ) (hs : Summable f) :
    (∑' n, f n) = f 0 + f 1 + f (-1) + (f 2 + f (-2)) +
      ∑' k : ℕ, (f ↑(k+3 : ℕ) + f (-↑(k+3 : ℕ))) := by
  obtain ⟨h₁,h₂⟩ := summable_int_iff_summable_nat_and_neg.mp hs
  have h₃ : Summable fun n : ℕ => f (-((n:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h₂
  rw [tsum_of_nat_of_neg_add_one h₁ h₃,
    ← h₁.sum_add_tsum_nat_add 3,← h₃.sum_add_tsum_nat_add 2]
  have hd : Summable (fun k : ℕ => f ↑(k+3 : ℕ)) := (summable_nat_add_iff 3).mpr h₁
  have he : Summable (fun k : ℕ => f (-↑(k+3 : ℕ))) := (summable_nat_add_iff 3).mpr h₂
  have hp : (∑' k : ℕ, (f ↑(k+3 : ℕ)+f (-↑(k+3 : ℕ)))) =
      (∑' k : ℕ, f ↑(k+3 : ℕ)) + (∑' k : ℕ, f (-↑(k+3 : ℕ))) :=
    hd.tsum_add he
  rw [hp]
  norm_num [sum_range_succ,add_assoc]
  ring

theorem Represents.expansion (h : S.Represents C) :
    Summable S.pairSum ∧
    2*C.energy = 2*S.P.center + S.P.near S.A + S.P.near S.B +
      S.pairSum 2 + ∑' k : ℕ, S.pairSum (k+3) := by
  obtain ⟨h₁,h₂⟩ := summable_int_iff_summable_nat_and_neg.mp h.layers
  refine ⟨h₁.add h₂,?_⟩
  rw [← h.energy,int_pair _ h.layers,S.zeroth,S.cap_sum 1 _ _ S.shift_one,
    S.cap_sum (-1) _ _ S.shift_neg]
  simp only [pairSum, Nat.cast_ofNat]

end Stack
end LJ
end
