import LJ.Positivity

/-! The infinite loss is strictly smaller than the nearest-neighbour Taylor gain unless N vanishes. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open Finset

structure Budget (m : Kind) : Prop where
  summable : Summable (reciprocal m)
  bound : ∑' s, reciprocal m s ≤ 1446/100

variable {m : Kind} {v : Dev}

theorem loss_summable (a : Controlled m v) (t : Budget m) : Summable (loss m v) :=
  Summable.of_nonneg_of_le (loss_pos a) (loss_bound a) (t.summable.mul_left (48*N m v))

theorem loss_total (a : Controlled m v) (t : Budget m) :
    ∑' s, loss m v s ≤ 1195/100*N m v := by
  have p := Code.score_bound a
  rw [Code.score_full] at p
  have h := (sum_le_sum (s := cube 7) (fun s _ => Code.single_le a s)).trans p
  rw [← mul_sum,mul_assoc,mul_le_mul_iff_of_pos_left Code.A_pos] at h
  have r := t.summable.mul_left (48*N m v)
  have g := loss_summable a t
  have e : ∑ s ∈ cube 7, (48*N m v*reciprocal m s-loss m v s) ≤
      ∑' s, (48*N m v*reciprocal m s-loss m v s) :=
    (r.sub g).sum_le_tsum _ (fun s _ => sub_nonneg.mpr (loss_bound a s))
  rw [sum_sub_distrib,r.tsum_sub g,tsum_mul_left] at e
  rw [sum_sub_distrib] at h
  have b := mul_le_mul_of_nonneg_left t.bound (N_pos m v)
  linarith only [h,e,b]

end LJ.Rigid
end
