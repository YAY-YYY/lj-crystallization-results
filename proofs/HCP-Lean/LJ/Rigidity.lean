import LJ.Variation

/-! Rigidity in the coordinates of any of the three stationary references. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


structure Equilibrium (m : Kind) (X L : ℝ) : Prop where
  range : Range m X L
  budget : Budget m
  finite : Summable (fun s => V (Q m X L s))
  balance : ∀ v : Dev, Small m v → ∑' s, drive m X L v s = 0

theorem rigidity {m : Kind} {X L : ℝ} {v : Dev}
    (e : Equilibrium m X L) (a : Controlled m v) (k : Near m X L v)
    (g : Summable (fun s => V (lengthSq m X L v s))) :
    (∑' s, V (Q m X L s)) + N m v/20 ≤ ∑' s, V (lengthSq m X L v s) := by
  have r := e.finite
  have d := drive_summable a.small e.range e.budget
  have t := loss_summable a e.budget
  have z := summable_of_ne_finset_zero (gain_support m v)
  have b := ((r.add d).add z).tsum_le_tsum (variation_point a e.range k) (g.add t)
  simp only [Pi.add_apply] at b
  rw [(r.add d).tsum_add z,r.tsum_add d,g.tsum_add t,e.balance v a.small,gain_total] at b
  linarith only [b,loss_total a e.budget]

end LJ.Rigid
end
