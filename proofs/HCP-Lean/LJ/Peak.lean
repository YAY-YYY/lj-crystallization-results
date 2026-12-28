import LJ.Theta

noncomputable section
namespace LJ.Theta
open Real

theorem peak_geom {v : ℝ} (hv : 0 < v) :
    peak v ≤ 1 + 2 * (exp (-v)/(1 - exp (-3*v))) := by
  have hs := (summable_int_iff_summable_nat_and_neg.mp (centered_summable hv)).1
  have ht := (summable_nat_add_iff 1).mpr hs
  have he (n : ℕ) : bump v 0 (-((n:ℤ)+1)) = bump v 0 ↑(n+1 : ℕ) := by simp [bump];left;ring
  have h₁ : 0 ≤ exp (-3*v) := (exp_pos _).le
  have h₂ : exp (-3*v) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h₃ : (∑' n : ℕ, bump v 0 ↑(n+1 : ℕ)) ≤ exp (-v) * ∑' n : ℕ, exp (-3*v)^n := by
    rw [← tsum_mul_left]
    refine ht.tsum_le_tsum ?_ ((summable_geometric_of_lt_one h₁ h₂).mul_left _)
    intro n
    simp only [bump,Int.cast_natCast,Nat.cast_add,Nat.cast_one,add_zero, ← exp_nat_mul,← exp_add,
      exp_le_exp]
    have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    push_cast
    nlinarith
  rw [tsum_geometric_of_lt_one h₁ h₂] at h₃
  rw [peak,tsum_of_nat_of_neg_add_one hs (by simp_rw [he];exact ht),hs.tsum_eq_zero_add]
  simp_rw [he]
  rw [show bump v 0 ↑(0:ℕ) = 1 by simp [bump],div_eq_mul_inv]
  linarith

theorem scaled {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) (I : Finset ℤ) :
    (∑ i ∈ I, exp (-t * (a*i+x)^2)) ≤
      (√(π/t) / a) * peak (π^2 / (t*a^2)) := by
  have hp := Real.pi_pos
  have hs := shifted (show 0 < π/(t*a^2) by positivity) (x/a)
  rw [show π/(π/(t*a^2)) = t*a^2 by field_simp,
    show π*(π/(t*a^2)) = π^2/(t*a^2) by ring,
    show π/(t*a^2) = (π/t)/a^2 by ring,Real.sqrt_div (by positivity),Real.sqrt_sq ha.le] at hs
  refine le_trans ?_ hs
  have e (n : ℤ) : exp (-t * (a*n+x)^2) = bump (t*a^2) (x/a) n := by
    rw [bump]
    congr 1
    field_simp
    ring
  simp_rw [e]
  exact (bump_sum (by positivity) _).sum_le_tsum _ (fun i _ => (exp_pos _).le)

end LJ.Theta
end
