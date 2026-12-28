import LJ.Double.Ball
import LJ.Double.Caps
import LJ.Edge.Plan

/-! A nonnegative broken line is bounded by a sum of initial segments.
The proof checks the two endpoint heights on every interpolation band. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace


structure Step where
  L : ℕ
  p : ℕ
  H : ℕ

def massAt (i : ℕ) : List Step → ℕ
  | [] => 0
  | z::zs => (if i ≤ z.L^2 then z.p else 0) + massAt i zs

def majorant (t : ℝ) : List Step → ℝ
  | [] => 0
  | z::zs => (if t ≤ (z.L:ℝ)/100000 then (z.p:ℝ)/Ramp.Y else 0) + majorant t zs

def envelopes (zs : List Step) : List Ramp.Knot → Bool
  | p::q::qs => decide (p.2 ≤ massAt q.1 zs) && decide (q.2 ≤ massAt q.1 zs) &&
      envelopes zs (q::qs)
  | _ => true

theorem majorant_nn (t : ℝ) (zs : List Step) : 0 ≤ majorant t zs := by
  induction zs with
  | nil => exact le_rfl
  | cons z zs ih =>
    rw [majorant]
    exact add_nonneg (by split <;> positivity) ih

theorem mass_le {i : ℕ} {t : ℝ} (hi : Ramp.X*t^2 < i) (zs : List Step) :
    (massAt i zs:ℝ)/Ramp.Y ≤ majorant t zs := by
  induction zs with
  | nil => simp [massAt,majorant]
  | cons z zs ih =>
    rw [massAt,majorant,Nat.cast_add,add_div]
    refine add_le_add ?_ ih
    by_cases hl : i ≤ z.L^2
    · have hh : t ≤ (z.L:ℝ)/100000 := by
        have hb : (i:ℝ) ≤ (z.L:ℝ)^2 := by exact_mod_cast hl
        apply le_of_sq_le_sq _ (by positivity)
        unfold Ramp.X at hi
        norm_num at hi
        linarith only [hb,hi]
      rw [if_pos hh,if_pos hl]
    · rw [if_neg hl,Nat.cast_zero,zero_div]
      split <;> positivity

theorem interp_le {p q : Ramp.Knot} {u : ℕ} {x : ℝ}
    (ha : p.2 ≤ u) (hb : q.2 ≤ u) (hp : p.1 ≤ Ramp.X*x) (hq : Ramp.X*x < q.1) :
    Ramp.interp p q x ≤ (u:ℝ)/Ramp.Y := by
  have hd := sub_pos.mpr (hp.trans_lt hq)
  have ha' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ha)
    (sub_nonneg.mpr hq.le)
  have hb' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hb)
    (sub_nonneg.mpr hp)
  rw [Ramp.interp,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ Ramp.Y_pos.le
  rw [div_le_iff₀ hd]
  linarith only [ha',hb']

theorem envelopes_sound {R : Ramp} {zs : List Step} (he : envelopes zs R.knots = true)
    (t : ℝ) : R.val (t^2) ≤ majorant t zs := by
  unfold Ramp.val
  cases h : R.knots with
  | nil => exact majorant_nn t zs
  | cons p qs =>
    rw [h] at he
    clear h
    induction qs generalizing p with
    | nil => exact majorant_nn t zs
    | cons q qs ih =>
      simp only [envelopes,Bool.and_eq_true,decide_eq_true_eq] at he
      rw [Ramp.eval_pair]
      split
      · exact majorant_nn t zs
      next h0 =>
        split
        next h1 =>
          exact (interp_le he.1.1 he.1.2 (le_of_not_gt h0) h1).trans (mass_le h1 zs)
        · exact ih q he.2

end LJ.Double
end
