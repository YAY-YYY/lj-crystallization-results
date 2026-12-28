import LJ.Double.Bound
import LJ.Edge.Slope

noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace


theorem spacing_of_taylor {b h : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hc : h < b * Slope.lower (Slope.piLow/n)) :
    Spacing b h n := by
  have hp : 0 < n := by omega
  have ha : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  have hπ : 0 ≤ Slope.piLow/(n:ℝ) :=
    div_nonneg (by norm_num [Slope.piLow]) hu.le
  refine ⟨hp,hb,hh,hc.trans_le (mul_le_mul_of_nonneg_left
    ((Slope.lower_le hπ).trans ?_) hb)⟩
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [hπ,Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ha)
    (div_le_div_of_nonneg_right Slope.piLow_lt.le hu.le)

structure Permit (o : Offer) (n k a b : ℕ) (zs : List Step) : Prop where
  chord : 0.18*d^2 ≤ 4*o.β^2
  narrow : Spacing o.β 0.162 n
  wide : Spacing o.β 0.381 k
  steps : ∀ z ∈ zs, z.test o = true
  envelope : envelopes zs o.ramp.knots = true
  small : numberOK zs 16200 n a = true
  big : numberOK zs 38100 k b = true

variable {X : Finset E} {o : Offer} {n k a b : ℕ} {zs : List Step}

theorem Permit.small_trace (h : Permit o n k a b zs) (hs : Sep d X) (m : E) :
    traceMass X o m 0.162 ≤ 2*n*allowance a := by
  have hh := trace_bound hs h.steps h.envelope h.small m
  norm_num at hh ⊢
  exact hh

theorem Permit.big_trace (h : Permit o n k a b zs) (hs : Sep d X) (m : E) :
    traceMass X o m 0.381 ≤ 2*k*allowance b := by
  have hh := trace_bound hs h.steps h.envelope h.big m
  norm_num at hh ⊢
  exact hh

end LJ.Double
end
