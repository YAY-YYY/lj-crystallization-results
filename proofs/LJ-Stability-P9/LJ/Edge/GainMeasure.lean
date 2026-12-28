import LJ.Edge.GainTable

/-! Measurability and boundedness at changes of the strict support.
No continuity of the row potential is assumed. -/
noncomputable section
namespace LJ.Edge.Gain

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

variable {X : Finset E}

theorem deficit_cont (X : Finset E) : Continuous (deficit X) := by
  have hc (z : E) (_hz : z ∈ X) : Continuous (fun v : E => wt (‖z-v‖^2)) := by
    unfold wt
    fun_prop
  exact continuous_const.sub (continuous_finset_sum X hc)

theorem deficit_le (X : Finset E) (v : E) : deficit X v ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ => le_max_left _ _)

theorem count_meas (X : Finset E) : Measurable (fun v => (active X v).card) := by
  let term (z v : E) : ℕ := if ‖z-v‖^2 < D then 1 else 0
  have he (v : E) : (active X v).card = ∑ z ∈ X, term z v := by
    unfold term active
    rw [sum_boole,Nat.cast_id]
  have hm (z : E) (_hz : z ∈ X) : Measurable (term z) := by
    have hc : Continuous (fun v : E => ‖z-v‖^2) := by fun_prop
    exact Measurable.ite (measurableSet_lt hc.measurable measurable_const)
      measurable_const measurable_const
  rw [funext he]
  exact Finset.measurable_sum X hm

theorem Row.pay_meas (r : Row) (X : Finset E) : Measurable (r.pay X) :=
  (((measurable_of_countable (fun k => (r.A k:ℝ))).comp (count_meas X)).mul
    (deficit_cont X).measurable).sub
    ((measurable_of_countable (fun k => (r.B k:ℝ))).comp (count_meas X))

def Row.limit (r : Row) := ∑ k ∈ range 5, ((r.A k:ℝ) + |(r.B k:ℝ)|)

theorem Row.pay_le (r : Row) (hs : Sep d X) (v : E) : ‖r.pay X v‖ ≤ r.limit := by
  have h : (active X v).card ∈ range 5 := mem_range.mpr (Nat.lt_succ_of_le (active_card hs v))
  unfold limit
  refine le_trans ?_ (single_le_sum (fun k _ => by positivity) h)
  rw [Real.norm_eq_abs]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (deficit_nn hs v))]
  exact add_le_add_right (mul_le_of_le_one_right (Nat.cast_nonneg _) (deficit_le X v)) _

theorem Row.integrable (r : Row) (hs : Sep d X) {f : ℝ → E}
    (hf : Continuous f) (a b : ℝ) : IntervalIntegrable (fun θ => r.pay X (f θ)) volume a b := by
  have hm : Measurable (fun θ => r.pay X (f θ)) := (r.pay_meas X).comp hf.measurable
  apply (intervalIntegrable_const (c:=r.limit)).mono_fun hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun θ =>
    (r.pay_le hs (f θ)).trans (le_trans (le_abs_self _) (Real.norm_eq_abs _).symm.le)

theorem total_integrable (rs : List Row) (hs : Sep d X) {f : ℝ → E}
    (hf : Continuous f) (a b : ℝ) : IntervalIntegrable (fun θ => total rs X (f θ)) volume a b := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    simp only [total_cons]
    exact (r.integrable hs hf a b).add ih

end LJ.Edge.Gain
end
