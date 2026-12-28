import LJ.Strain

/-! Translation between the screened squared distances and the neighbourhood used by rigidity. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open Finset

def lengthSq (m : Kind) (X L : ℝ) (v : Dev) (s : Site) := Q m X L s+diff m v s

def Near (m : Kind) (X L : ℝ) (v : Dev) :=
  (∑ s ∈ nn m, (lengthSq m X L v s-943/1000)^2) ≤ 897/100000

variable {m : Kind} {X L : ℝ} {v : Dev} {s : Site}

theorem Near.bonds (p : Near m X L v) (h : s ∈ nn m) :
    848/1000 ≤ lengthSq m X L v s ∧ lengthSq m X L v s ≤ 1038/1000 := by
  have b := le_trans (single_le_sum (f := fun i => (lengthSq m X L v i-943/1000)^2)
    (fun i _ => sq_nonneg _) h) p
  constructor <;> nlinarith

theorem Near.small (p : Near m X L v) (r : Range m X L) : Small m v := by
  have f (s : Site) (hs : s ∈ nn m) : diff m v s^2 ≤ 
      21/20*(lengthSq m X L v s-943/1000)^2+21*(13/10000:ℝ)^2 := by
    have b : |Q m X L s-943/1000| ≤ 13/10000 := by
      rw [nn_Q hs]; split
      · exact r.lo
      exact r.lx
    have e := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at e
    unfold lengthSq
    linarith only [e,sq_nonneg (diff m v s+21*(Q m X L s-943/1000))]
  have d := sum_le_sum f
  rw [sum_diff,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,nn_count,Nat.cast_ofNat] at d
  unfold Near at p
  unfold Small
  linarith only [p,d]

end LJ.Rigid
end
