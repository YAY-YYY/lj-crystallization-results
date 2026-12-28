import LJ.LossSum
import LJ.Near

/-! First and second variation estimates. The origin is retained as a zero summand. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open Finset Filter

def drive (m : Kind) (X L : ℝ) (v : Dev) (s : Site) := slope (Q m X L s)*D m v s

def gain (m : Kind) (v : Dev) (s : Site) :=
  if s ∈ nn m then 12*D m v s^2 else 0

variable {m : Kind} {X L : ℝ} {v : Dev} {s : Site}

theorem eventually_outer (m : Kind) : ∀ᶠ s in cofinite, 2 ≤ R m s := by
  rw [eventually_cofinite]
  refine ((nn m).finite_toSet.insert origin).subset ?_
  intro s hs
  rcases cases_site m s with h|h|h
  · exact .inl h
  · exact .inr h
  exact (hs h).elim

theorem drive_bound (p : Small m v) (r : Range m X L) (h : 2 ≤ R m s) :
    ‖drive m X L v s‖ ≤ 8*reciprocal m s := by
  have t : 0 < R m s := by linarith
  have b : 1 ≤ Q m X L s := by linarith [Q_lower r s]
  have a : 0 ≤ slope (Q m X L s) := by
    have e : 1 ≤ Q m X L s^3 := one_le_pow₀ b
    unfold slope
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr e)) (by positivity)
  have c : |D m v s| ≤ R m s := by
    rw [← sq_le_sq₀ (abs_nonneg _) t.le,sq_abs]
    have f := mul_le_mul_of_nonneg_right (show N m v ≤ 1/100 from p) (sq_nonneg (R m s))
    linarith only [D_sq h v,f,sq_nonneg (R m s)]
  rw [drive,Real.norm_eq_abs,abs_mul,abs_of_nonneg a]
  refine (mul_le_mul (slope_bound h (Q_lower r s)) c (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold reciprocal
  field_simp
  ring

theorem drive_summable (p : Small m v) (r : Range m X L) (b : Budget m) :
    Summable (drive m X L v) :=
  Summable.of_norm_bounded_eventually _ (b.summable.mul_left 8)
    ((eventually_outer m).mono fun _ h => drive_bound p r h)

theorem gain_support (m : Kind) (v : Dev) : ∀ s ∉ nn m, gain m v s = 0 :=
  fun _ h => if_neg h

theorem gain_total (m : Kind) (v : Dev) : ∑' s, gain m v s = 12*N m v := by
  rw [tsum_eq_sum (gain_support m v),← norm_sum,mul_sum]
  exact sum_congr rfl fun _ h => if_pos h

theorem variation_point (p : Controlled m v) (r : Range m X L)
    (k : Near m X L v) (s : Site) :
    V (Q m X L s)+drive m X L v s+gain m v s ≤ V (lengthSq m X L v s)+loss m v s := by
  rcases cases_site m s with h|h|h
  · subst s
    have t : origin ∉ nn m := by cases m <;> decide +kernel
    simp [drive,gain,if_neg t,loss,lengthSq,diff,D,Q,R,ρ,x,y,i,j,shift,origin,flag,layer]
  · have e : 941/1000 ≤ Q m X L s ∧ Q m X L s ≤ 945/1000 := by
      rw [nn_Q h]; split
      · exact ⟨r.ll,r.lh⟩
      exact ⟨r.xl,r.xh⟩
    have d := k.bonds h
    have b := near_V (by linarith [e.1] : 0 < Q m X L s)
      (by linarith [d.1] : 0 < lengthSq m X L v s) e.2 d.2
    have z : lengthSq m X L v s-Q m X L s = D m v s := by
      rw [lengthSq,nn_diff h,add_sub_cancel_left]
    rw [z] at b
    rw [gain,if_pos h,drive]
    exact b.trans (le_add_of_nonneg_right (loss_pos p _))
  · have t : s ∉ nn m := fun e => by linarith [(nn_eq e).1]
    have b := outer_V h (Q_lower r s) (outer_pos p r h)
    have f := mul_le_mul_of_nonneg_right (slope_bound h (Q_lower r s))
      (mul_nonneg (drift_pos s) p.upos)
    simp only [add_sub_cancel_left] at b
    simp only [lengthSq,gain,if_neg t,drive,loss,if_pos h]
    simp only [diff,drift] at b f ⊢
    linarith only [b,f]

end LJ.Rigid
end
