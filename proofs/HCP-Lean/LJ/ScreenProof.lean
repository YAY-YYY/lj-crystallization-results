import LJ.Seven
import LJ.PanelProof
import LJ.Nine

/-! A sound real-variable interpretation of the entire integer checker. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

open Theta
variable {B : Box} {v : R6} {h u w : ℝ} {m : ℕ} {P : Plane} {p : Plan}

def lowerSide (m : ℕ) (v : R6) (h : ℝ) :=
  seven v + sumV rows v - rem v - bill m h (delta v)

def OutsideOrClose (v : R6) (y : ℝ) : Prop :=
  -(8593/1000) ≤ y ∨ ∃ sq : Bool, -(8629/1000)+4*debt v sq ≤ y

theorem OutsideOrClose.mono {x y : ℝ} (h : OutsideOrClose v x) (a : x ≤ y) :
    OutsideOrClose v y := by
  rcases h with h|⟨q,h⟩
  · exact .inl (h.trans a)
  · exact .inr ⟨q,h.trans a⟩

theorem leaf_bound (r : Rule P (shape m) (tailC m)) (a : Valid v h u w)
    (i : Inside B v) (z : Positive B) (s : ∀ t ∈ rows, 760384 ≤ len t v)
    (ok : leaf m B p = true) :
    (p.goal:ℝ) ≤ (H:ℝ)*(lowerSide m v h-penalty p v) := by
  simp only [leaf,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with bad|⟨⟨⟨⟨maj,f1⟩,f2⟩,f3⟩,f4⟩
  · have hx : (B.hr p:ℝ) < B.hl := by exact_mod_cast bad
    exact False.elim (not_le.mpr hx ((i.heightLower a).trans (i.heightUpper a p)))
  obtain ⟨hd,hg,t,k,ht,hk,y⟩ := major_bound r a i maj
  obtain ⟨j,hj⟩ : ∃ j, faceOK B p t k j = true := by
    rcases ht with rfl|rfl <;> rcases hk with rfl|rfl
    · exact ⟨_,f1⟩
    · exact ⟨_,f2⟩
    · exact ⟨_,f3⟩
    · exact ⟨_,f4⟩
  rw [faceOK,decide_eq_true_eq] at hj
  refine (Int.cast_le.mpr hj).trans ((finish_le i a z p j _).trans ?_)
  have ef : (farLine B p t k).atV v ≤ -(H:ℝ)*bill m h (delta v) := by
    refine (i.far_support a hd p t k).trans ?_
    have b := mul_le_mul_of_nonpos_left y
      (show -16*(G:ℝ)^2 ≤ 0 by nlinarith [sq_nonneg (G:ℝ)])
    unfold H
    push_cast
    unfold scaled at b
    linarith only [b]
  rw [Lin.at_plus,mainLine,Lin.at_shift,Lin.at_plus]
  unfold lowerSide
  linarith only [panel_le i s,i.omit a z hg,ef]

theorem Certified.sound (c : Certified m B) (r : Rule P (shape m) (tailC m))
    (a : Valid v h u w) (i : Inside B v) (z : Positive B) (s : ∀ t ∈ rows, 760384 ≤ len t v) :
    OutsideOrClose v (lowerSide m v h) := by
  obtain ⟨_,p,j,b,k⟩ := c.locate a i z
  have e := leaf_bound r a j b s k
  by_cases g : p.mode = 0
  · left
    norm_num [Plan.goal,penalty,g,H,S,G] at e
    linarith only [e]
  · right
    refine ⟨decide (1 < p.mode),?_⟩
    norm_num [Plan.goal,penalty,g,H,S,G] at e
    linarith only [e]

end LJ.Screen
end
