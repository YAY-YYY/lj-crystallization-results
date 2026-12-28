import LJ.IntegralKernel

/-! Soundness of the rational evaluation of the Laplace transform. -/
noncomputable section
namespace LJ.IP
open Laplace Complex

theorem lap_pos (p : Poly) (n : ℕ) (r : ℝ) : 0 < ev (lap p n).2.2 (r^2) := by
  induction p generalizing n with
  | nil => simp [lap,ev]
  | cons a p ih =>
    simp only [lap,ev_lin,Int.cast_one,one_mul]
    exact mul_pos (by positivity) (ih _)

theorem lap_value (p : Poly) (n : ℕ) (r : ℝ) :
    transform p n r * (ev (lap p n).2.2 (r^2):ℂ) =
    ev (lap p n).1 (r^2) + (r:ℂ)*ev (lap p n).2.1 (r^2)*I := by
  induction p generalizing n with
  | nil => simp [transform,lap,ev]
  | cons a p ih =>
    rw [transform,div_mul_eq_mul_div,div_eq_iff (den_ne r)]
    simp only [lap,ev_plus,ev_times,ev_lin,ev]
    push_cast
    rw [den]
    linear_combination (1+(r:ℂ)^2) * ih (n+1) +
      ((r:ℂ)^2 * (a*(fact n:ℂ)*ev (lap p (n+1)).2.2 (r^2) +
        ev (lap p (n+1)).1 (r^2) + ev (lap p (n+1)).2.1 (r^2))) * I_sq

theorem K_rat (p : Poly) {r : ℝ} (hr : r ≠ 0) :
    K p 0 r * ev (lap p 0).2.2 (r^2) = ev (lap p 0).2.1 (r^2) := by
  rw [K_transform p 0 hr,pow_zero,div_one,div_mul_eq_mul_div,div_eq_iff hr]
  simpa [mul_comm] using congrArg Complex.im (lap_value p 0 r)

theorem residual_ev (p : Poly) (a b m : ℤ) (x : ℝ) :
    ev (residual p a b m) x = (a-b*x^3+m*x^6)*ev (lap p 0).2.2 x -
      x^6*ev (lap p 0).2.1 x := by
  simp only [residual,ev_plus,ev_times,ev_triple]
  push_cast
  ring

theorem K_bound (p : Poly) {a b m : ℤ} {r s L : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : a*s^12 = L) (hb : b*s^6 = 2*L)
    (h : 0 ≤ ev (residual p a b m) ((r/s)^2)) :
    K p 0 (r/s) ≤ 2*L*(1/r^12/2 - 1/r^6) + m := by
  have ht : 0 < r/s := by positivity
  rw [residual_ev, ← K_rat p ht.ne'] at h
  let t := r/s
  have he : 0 ≤ (a-b*(t^2)^3+m*(t^2)^6) - (t^2)^6*K p 0 t := by
    apply nonneg_of_mul_nonneg_left _ (lap_pos p 0 t)
    rw [sub_mul,mul_assoc ((t^2)^6)]
    exact h
  have hlt := (le_div_iff₀' (by positivity : 0 < (t^2)^6)).mpr (sub_nonneg.mp he)
  refine hlt.trans_eq ?_
  unfold t
  field_simp
  linear_combination 2*s^18*r^18 * ha - 2*s^18*r^24 * hb

end LJ.IP
end
