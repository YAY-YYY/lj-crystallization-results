import LJ.Power

/-! Checked exponential starting intervals from finite real Taylor bounds. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


namespace Code

theorem hu_ok (hi : Bool) : relates hi (hu+hi.toNat) (exp (-1/576)) := by
  have e := Real.exp_bound (by norm_num [abs_div] : |(-1/576:ℝ)| ≤ 1) (by decide : 0 < 10)
  rw [abs_le] at e
  norm_num [abs_div,Finset.sum_range_succ,Nat.factorial] at e
  cases hi <;> norm_num [relates,hu,Z] <;> linarith only [e.1,e.2]

theorem hv_ok (hi : Bool) : relates hi (hv+hi.toNat) (exp (-(B/16))) := by
  have e := Real.exp_bound (by norm_num [B,abs_div] : |-(B/16)| ≤ 1) (by decide : 0 < 16)
  rw [abs_le] at e
  norm_num [abs_div,Finset.sum_range_succ,Nat.factorial,B] at e
  cases hi <;> norm_num [relates,hv,Z,B] <;> linarith only [e.1,e.2]

theorem hu_power (hi : Bool) (n : ℕ) :
    relates hi (power hi hu 18 n) (exp (n*(-1/576))) := by
  rw [Real.exp_nat_mul]
  exact power_ok ⟨(exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩ (hu_ok _) _ _

theorem hv_power (hi : Bool) (n : ℕ) :
    relates hi (power hi hv 14 n) (exp (n*(-(B/16)))) := by
  rw [Real.exp_nat_mul]
  exact power_ok ⟨(exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num [B])⟩ (hv_ok _) _ _

end Code

end LJ.Ewald
end
