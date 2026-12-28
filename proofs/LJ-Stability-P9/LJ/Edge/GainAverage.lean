import LJ.Edge.GainMeasure

/-! Rotation-invariant averaging of the summed row potentials. -/
noncomputable section
namespace LJ.Edge.Gain

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

/-- All squared chord lengths up to q can be attained by fixed phase shifts. -/
structure Orbit (f : ℝ → E) (q : ℝ) : Prop where
  cont : Continuous f
  periodic : Function.Periodic f (2*π)
  chord : ∀ t, 0 ≤ t → t ≤ q → ∃ φ, ∀ θ, ‖f θ - f (θ+φ)‖^2 = t

variable {X : Finset E} {rs : List Row} {n m N B : ℕ} {q : ℝ} {f : ℝ → E}

theorem observer_chord (a b : ℝ) (x y : E) (θ φ : ℝ) :
    ‖observer a b x y θ - observer a b x y (θ+φ)‖^2 = 2*b^2*(1-Real.cos φ) := by
  have hc := Real.cos_sub (θ+φ) θ
  rw [add_sub_cancel_left] at hc
  rw [observer,observer,add_sub_add_left_eq_sub,← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map,coord_sq]
  norm_num [place,LJ.Angular.axis,EuclideanSpace.single_apply,PiLp.sub_apply,
    PiLp.add_apply,PiLp.smul_apply,show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]
  linear_combination b^2 * Real.cos_sq_add_sin_sq θ +
    b^2 * Real.cos_sq_add_sin_sq (θ+φ) + 2*b^2 * hc

theorem observer_orbit (a b : ℝ) (x y : E) : Orbit (observer a b x y) (4*b^2) := by
  constructor
  · unfold observer
    have hp := place_cont a b ‖x-y‖
    fun_prop
  · intro θ
    simp only [observer,place,Real.cos_add_two_pi,Real.sin_add_two_pi]
  · intro t ht hq
    by_cases hb : b = 0
    · rw [hb] at hq
      norm_num at hq
      exact ⟨0,fun θ => by rw [observer_chord,Real.cos_zero,sub_self,mul_zero,
        le_antisymm hq ht]⟩
    have hm : 0 < 2*b^2 := by positivity
    have hl : -1 ≤ 1-t/(2*b^2) := by
      rw [le_sub_comm,div_le_iff₀ hm]
      linarith only [hq]
    have hh : 1-t/(2*b^2) ≤ 1 := sub_le_self _ (div_nonneg ht hm.le)
    refine ⟨Real.arccos (1-t/(2*b^2)),fun θ => ?_⟩
    rw [observer_chord,Real.cos_arccos hl hh,sub_sub_cancel,mul_div_cancel₀ _ hm.ne']

theorem Row.integral_nn {r : Row} (hs : Sep d X) (ho : Orbit f q) (hn : 0 < n)
    (hm : (m:ℝ)/n*D ≤ q) (he : r.valid n m = true) :
    0 ≤ ∫ θ in (0:ℝ)..2*π, r.pay X (f θ) := by
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (chord_le he))
      (Nat.cast_nonneg n)) D_pos.le
  have hd := D_pos
  obtain ⟨φ,hφ⟩ := ho.chord _ (by positivity) (hc.trans hm)
  have hh : 0 ≤ ∫ θ in (0:ℝ)..2*π, r.pay X (f θ)+r.pay X (f (θ+φ)) :=
    intervalIntegral.integral_nonneg (by positivity) (fun θ _ => bound hs hn he (hφ θ))
  have hφc : Continuous (fun θ => f (θ+φ)) := ho.cont.comp (continuous_id.add continuous_const)
  have hp := (ho.periodic.comp (r.pay X)).intervalIntegral_add_eq φ 0
  simp only [Function.comp_apply,zero_add] at hp
  rw [intervalIntegral.integral_add (r.integrable hs ho.cont _ _) (r.integrable hs hφc _ _),
    intervalIntegral.integral_comp_add_right (fun θ => r.pay X (f θ)) φ,
    zero_add,add_comm (2*π) φ,hp] at hh
  linarith only [hh]

theorem total_integral_nn (hs : Sep d X) (ho : Orbit f q) (hn : 0 < n)
    (hm : (m:ℝ)/n*D ≤ q) (he : ∀ r ∈ rs, r.valid n m = true) :
    0 ≤ ∫ θ in (0:ℝ)..2*π, total rs X (f θ) := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    simp only [total_cons]
    rw [intervalIntegral.integral_add (r.integrable hs ho.cont _ _)
      (total_integrable rs hs ho.cont _ _)]
    exact add_nonneg (r.integral_nn hs ho hn hm (he r (List.mem_cons_self)))
      (ih (fun s hs => he s (List.mem_cons_of_mem r hs)))

theorem Certified.mean (he : Certified rs n m N B) (hs : Sep d X)
    (ho : Orbit f q) (hm : (m:ℝ)/n*D ≤ q) :
    (B:ℝ)/N ≤ avg (fun θ => deficit X (f θ)) := by
  have hd : Continuous (fun θ => deficit X (f θ)) := (deficit_cont X).comp ho.cont
  have hi := (hd.intervalIntegrable (μ:=volume) 0 (2*π)).const_mul (N:ℝ)
  have hb : IntervalIntegrable (fun _ => (B:ℝ)) volume 0 (2*π) := intervalIntegrable_const
  have hp := total_integral_nn hs ho he.chord hm he.rows
  have ht := hp.trans (intervalIntegral.integral_mono (by positivity)
    (total_integrable rs hs ho.cont 0 (2*π)) (hi.sub hb) (fun θ => he.bound hs (f θ)))
  rw [intervalIntegral.integral_sub hi hb,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at ht
  rw [avg,← div_eq_inv_mul,div_le_div_iff₀ (Nat.cast_pos.mpr he.den) (by positivity)]
  linarith only [ht]

end LJ.Edge.Gain
end
