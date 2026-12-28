import LJ.Double.Pair

/-! The only functions here with a possible discontinuity are indicators
of closed balls. Their interval integrals are bounded by finite sums. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

open MeasureTheory

abbrev IntegrableTurn (g : ℝ → ℝ) := IntervalIntegrable g volume 0 (2*π)

theorem turn_sum {ι : Type} (s : Finset ι) {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntegrableTurn (F i)) :
    IntegrableTurn (fun θ => ∑ i ∈ s, F i θ) := by
  simpa only [← sum_apply] using IntervalIntegrable.sum s h

theorem avg_sum {ι : Type} (s : Finset ι) {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntegrableTurn (F i)) :
    avg (fun θ => ∑ i ∈ s, F i θ) = ∑ i ∈ s, avg (F i) := by
  unfold avg
  rw [intervalIntegral.integral_finset_sum h,mul_sum]

theorem avg_mono {g k : ℝ → ℝ} (hg : IntegrableTurn g) (hk : IntegrableTurn k)
    (h : ∀ θ, g θ ≤ k θ) : avg g ≤ avg k :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono (by positivity) hg hk h) (by positivity)

theorem avg_add {g k : ℝ → ℝ} (hg : IntegrableTurn g) (hk : IntegrableTurn k) :
    avg (fun θ => g θ + k θ) = avg g + avg k := by
  unfold avg
  rw [intervalIntegral.integral_add hg hk,mul_add]

theorem avg_shift {f : ℝ → E} {q : ℝ} (ho : Orbit f q) (g : E → ℝ) (φ : ℝ) :
    avg (fun θ => g (f (θ+φ))) = avg (fun θ => g (f θ)) := by
  have hp := (ho.periodic.comp g).intervalIntegral_add_eq φ 0
  simp only [Function.comp_apply,zero_add] at hp
  rw [avg,avg,intervalIntegral.integral_comp_add_right (fun θ => g (f θ)) φ,
    zero_add,add_comm (2*π) φ,hp]

variable {f : ℝ → E}

theorem hit_int (hf : Continuous f) (m : E) (r : ℝ) :
    IntegrableTurn (fun θ => hit (f θ) m r) := by
  have hm : Measurable (fun θ => hit (f θ) m r) := by
    unfold hit
    exact Measurable.ite (measurableSet_le ((hf.sub continuous_const).norm.measurable)
      measurable_const) measurable_const measurable_const
  apply (intervalIntegrable_const (c:=(1:ℝ))).mono_fun hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun θ => by dsimp only [hit]; split <;> norm_num

theorem item_int (hf : Continuous f) (x y : E) :
    IntegrableTurn (fun θ => item (f θ) x y) := by
  by_cases h : x = y
  · simp only [item,if_pos h]
    exact intervalIntegrable_const
  simp only [item,if_neg h]
  exact (((hit_int hf _ _).const_mul _).add ((hit_int hf _ _).const_mul _)).div_const _

theorem paid_int (hf : Continuous f) (X : Finset E) :
    IntegrableTurn (fun θ => paid X (f θ)) :=
  turn_sum X (F:=fun x θ => ∑ y ∈ X, item (f θ) x y)
    fun x _ => turn_sum X (F:=fun y θ => item (f θ) x y) fun y _ => item_int hf x y

theorem avg_paid (hf : Continuous f) (X : Finset E) :
    avg (fun θ => paid X (f θ)) =
      ∑ x ∈ X, ∑ y ∈ X, avg (fun θ => item (f θ) x y) := by
  have h (x : E) (y : E) (_ : y ∈ X) := item_int hf x y
  unfold paid
  rw [avg_sum X (F:=fun x θ => ∑ y ∈ X, item (f θ) x y)
    (fun x _ => turn_sum _ (h x))]
  exact sum_congr rfl fun x _ => avg_sum X (h x)

theorem mean_deficit {X : Finset E} (hs : Sep d X) {q : ℝ} (ho : Orbit f q)
    (hq : 0.18*d^2 ≤ q) :
    0.09 ≤ avg (fun θ => deficit X (f θ)) + avg (fun θ => paid X (f θ)) := by
  let g (v : E) := deficit X v + paid X v
  obtain ⟨φ,hφ⟩ := ho.chord _ (by positivity) hq
  have hf : Continuous (fun θ => f (θ+φ)) := ho.cont.comp (continuous_id.add continuous_const)
  have hdi : IntegrableTurn (fun θ => deficit X (f θ)) :=
    ((deficit_cont X).comp ho.cont).intervalIntegrable _ _
  have h1 : IntegrableTurn (fun θ => g (f θ)) := hdi.add (paid_int ho.cont X)
  have h2 : IntegrableTurn (fun θ => g (f (θ+φ))) :=
    (((deficit_cont X).comp hf).intervalIntegrable _ _).add (paid_int hf X)
  have he := avg_mono (g:=fun _ => (0.18:ℝ)) intervalIntegrable_const (h1.add h2)
    (fun θ => phase_pair hs (hφ θ))
  rw [avg_const,avg_add h1 h2,avg_shift ho g φ] at he
  rw [← avg_add hdi (paid_int ho.cont X)]
  change 0.09 ≤ avg (fun θ => g (f θ))
  linarith only [he]

end LJ.Double
end
