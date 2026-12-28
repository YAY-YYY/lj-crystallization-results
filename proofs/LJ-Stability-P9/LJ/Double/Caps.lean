import LJ.Double.Spacing

noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

open MeasureTheory

def reach (a b h : ℝ) (x y m : E) :=
  if ‖x-m‖ ≤ Real.sqrt (a^2*‖x-y‖^2+b^2) + h then (1:ℝ) else 0

theorem reach_nn (a b h : ℝ) (x y m : E) : 0 ≤ reach a b h x y m := by
  unfold reach;split <;> norm_num

theorem can_reach {a b h θ : ℝ} {x y m : E} (h0 : ‖observer a b x y θ - m‖ ≤ h) :
    ‖x-m‖ ≤ Real.sqrt (a^2*‖x-y‖^2+b^2) + h := by
  have hx : ‖x-observer a b x y θ‖ = Real.sqrt (a^2*‖x-y‖^2+b^2) := by
    rw [observer,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,LinearIsometryEquiv.norm_map,
      ← first_endpoint_sq,zero_sub,norm_neg,Real.sqrt_sq (norm_nonneg _)]
  have hh := dist_triangle x (observer a b x y θ) m
  simp only [dist_eq_norm] at hh
  exact hh.trans (add_le_add hx.le h0)

theorem Spacing.mean {b h : ℝ} {n : ℕ} (H : Spacing b h n) (a : ℝ) (x y m : E) :
    avg (fun θ => hit (observer a b x y θ) m h) ≤ reach a b h x y m / n := by
  have ho := observer_orbit a b x y
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr H.pos
  unfold reach
  split
  · let F (i : ℕ) (θ : ℝ) := hit (observer a b x y (θ+phase n i)) m h
    have hi (i : ℕ) (_ : i ∈ range n) : IntegrableTurn (F i) :=
      hit_int (f:=fun θ => observer a b x y (θ+phase n i))
        (ho.cont.comp (continuous_id.add continuous_const)) m h
    have ha := avg_mono (k:=fun _ => (1:ℝ)) (turn_sum (range n) hi) intervalIntegrable_const
      (fun θ => H.sparse a θ x y m)
    have hs (i : ℕ) : avg (F i) = avg (fun θ => hit (observer a b x y θ) m h) :=
      avg_shift ho (fun v => hit v m h) (phase n i)
    rw [avg_const,avg_sum (range n) hi] at ha
    simp only [hs,sum_const,card_range,nsmul_eq_mul] at ha
    exact (le_div_iff₀' hn).mpr ha
  · rename_i hh
    have he (θ : ℝ) : hit (observer a b x y θ) m h = 0 :=
      if_neg (fun hv => hh (can_reach hv))
    rw [funext he,avg_const,zero_div]

theorem Spacing.item_mean {b : ℝ} {n k : ℕ} (H : Spacing b 0.162 n)
    (J : Spacing b 0.381 k) (a : ℝ) (x y u v : E) :
    avg (fun θ => item (observer a b x y θ) u v) ≤
      if u = v then 0 else
        (extra ‖u-v‖*(reach a b 0.162 x y (mid u v) / n) +
        far ‖u-v‖*(reach a b 0.381 x y (mid u v) / k))/2 := by
  by_cases he : u = v
  · simp only [item,if_pos he,avg_const,le_refl]
  simp only [item,if_neg he]
  have ht := (observer_orbit a b x y).cont
  have hi := (hit_int ht (mid u v) 0.162).const_mul (extra ‖u-v‖)
  have hj := (hit_int ht (mid u v) 0.381).const_mul (far ‖u-v‖)
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left (H.mean a x y (mid u v)) (extra_nn ‖u-v‖))
    (mul_le_mul_of_nonneg_left (J.mean a x y (mid u v)) (far_nn ‖u-v‖))
  unfold avg at *
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  linarith only [hh]

end LJ.Double
end
