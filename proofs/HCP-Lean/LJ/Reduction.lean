import LJ.Split

/-! A six-real-variable criterion applying to each side of an arbitrary two-site competitor. -/
noncomputable section
namespace LJ
open Finset Filter Real Theta

theorem Theta.Rule.side_tail {P : Plane} {f : ℝ → ℝ} {c : ℝ} (h : Rule P f c)
    (A : Cap) (m : ℕ) :
    (∑ j ∈ range m, f (↑(j+3 : ℕ)*A.g)) ≤ c*cTail/A.g^4 := by
  have hp := A.gp
  calc
    _ ≤ ∑ j ∈ range m, (c/A.g^4)*(1/((j:ℝ)+3)^4) := by
      refine sum_le_sum (fun j _ => ?_)
      have hx : 1146/1000 ≤ ↑(j+3 : ℕ)*A.g := by
        push_cast
        nlinarith [A.low,Nat.cast_nonneg (α := ℝ) j]
      refine (h.tail _ hx).trans_eq ?_
      push_cast
      rw [mul_pow,mul_comm (((j:ℝ)+3)^4),← div_div]
      ring
    _ = (c/A.g^4)*∑ j ∈ range m, 1/((j:ℝ)+3)^4 := by rw [← mul_sum]
    _ ≤ (c/A.g^4)*cTail := mul_le_mul_of_nonneg_left (tail4 m)
      (div_nonneg h.positive (by positivity))
    _ = _ := by ring

namespace Stack
variable {S : Stack} {C : Cell} {f : ℝ → ℝ} {c : ℝ}

theorem Represents.rest (h : S.Represents C) (r : Rule S.P f c) :
    -(π/S.P.area)*(c*cTail/S.A.g^4+c*cTail/S.B.g^4) ≤ ∑' j : ℕ, S.pairSum (j+3) := by
  have ht : Summable (fun j : ℕ => S.pairSum (j+3)) :=
    (summable_nat_add_iff 3).mpr h.expansion.1
  apply ge_of_tendsto ht.hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro m
  have hp := div_pos pi_pos S.P.area_pos
  have he := mul_le_mul_of_nonpos_left (add_le_add (r.side_tail S.A m) (r.side_tail S.B m))
    (neg_nonpos.mpr hp.le)
  rw [← sum_add_distrib,mul_sum] at he
  exact he.trans (sum_le_sum fun j _ => h.paired r.valid r.convex (n := j+3) (by omega))

theorem Represents.comparison (h : S.Represents C) (r : Rule S.P f c) :
    S.P.side f c S.A + S.P.side f c S.B ≤ 2*C.energy := by
  have hp : -(π/S.P.area)*(f (2*S.A.g)+f (2*S.B.g)) ≤ S.pairSum 2 := by
    simpa only [Nat.cast_ofNat,pairSum] using h.paired r.valid r.convex (n := 2) (by decide)
  rw [h.expansion.2]
  unfold Plane.side Plane.far
  linarith only [hp,h.rest r]

theorem Represents.choose_sides (h : S.Represents C) (he : C.energy ≤ -(8611/1000))
    (r : Rule S.P f c) {y : ℝ} (hl : ∀ A, S.P.Fits A → y ≤ S.P.side f c A) :
    S.P.side f c S.A ≤ -(17222/1000) - y ∧ S.P.side f c S.B ≤ -(17222/1000) - y := by
  have a := hl S.A (h.fits _ _ _ S.shift_one)
  have b := hl S.B (h.fits _ _ _ S.shift_neg)
  constructor <;> linarith only [a,b,he,h.comparison r]

end Stack

theorem reduce (C : Cell) (he : C.energy ≤ -(8611/1000)) :
    ∃ S : Stack, S.Represents C ∧ S.P.Fits S.A ∧ S.P.Fits S.B ∧
      ∀ f c, Rule S.P f c → S.P.side f c S.A + S.P.side f c S.B ≤ 2*C.energy := by
  obtain ⟨S,h⟩ := Frame.stack_of_tight (Cell.tight (by linarith : C.energy ≤ -(861/100)))
  exact ⟨S,h,h.fits _ _ _ S.shift_one,h.fits _ _ _ S.shift_neg,fun _ _ => h.comparison⟩

end LJ
end
