import LJ.Hexagonal
import LJ.HexRotate

/-! The two scalar stationarity equations cancel the first variation in every direction. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


namespace Hex

variable {p : Pos × Pos}

theorem moment (hp : BestHCP p) (k : ℕ) (hk : k ≤ 1) :
    XH p^3 * M 3 k (p.2.val^2) - M 6 k (p.2.val^2) = 0 := by
  have h := (bestHCP_stat hp).2
  unfold stat at h
  have t := M_pos le_rfl (pow_pos p.2.property 2)
  rw [XH,← pow_mul,show 2*3=6 by rfl,bestHCP_moments hp]
  interval_cases k
  · rw [div_mul_cancel₀ _ t.ne',sub_self]
  rw [sub_eq_zero,div_mul_eq_mul_div,div_eq_iff t.ne']
  linarith only [h]

theorem hasZero (hp : BestHCP p) (k : ℕ) (hk : k ≤ 1) :
    HasSum (fun s => 6/XH p^7 * (XH p^3*weight 3 k (p.2.val^2) s -
      weight 6 k (p.2.val^2) s)) 0 := by
  have b := pow_pos p.2.property 2
  have h := ((((weight_sum le_rfl k b).hasSum.mul_left (XH p^3)).sub
    (weight_sum (by decide : 3 ≤ 6) k b).hasSum).mul_left (6/XH p^7))
  have t := moment hp k hk
  unfold M at t
  rw [t,mul_zero] at h
  exact h

theorem radial_zero (hp : BestHCP p) :
    HasSum (fun s => slope (XH p*LJ.q (p.2.val^2) s)*LJ.q (p.2.val^2) s) 0 := by
  apply (hasZero hp 0 (by decide)).congr_fun
  intro s
  simp [radial_identity,weight]

theorem vertical_zero (hp : BestHCP p) :
    HasSum (fun s => slope (XH p*LJ.q (p.2.val^2) s)*vert s) 0 := by
  apply (hasZero hp 1 le_rfl).congr_fun
  intro s
  by_cases hs : s = origin
  · subst s; simp [weight,slope]
  have h := q_pos (pow_pos p.2.property 2) hs
  have e : 0 < XH p := pow_pos p.1.property 2
  unfold weight slope
  field_simp
  ring

theorem equilibrium (hp : BestHCP p) : Equilibrium .aba (XH p) (LH p) := by
  refine ⟨hex_range hp,hex_budget,(energy_aba p).1,?_⟩
  intro v hv
  have h := drive_summable hv (hex_range hp) hex_budget
  apply (sum_two reflect (sum_three rot h.hasSum)).unique
  have b := ((radial_zero hp).mul_left v.t).add
    ((vertical_zero hp).mul_left (v.l-v.t*(1/3+p.2.val^2)))
  rw [mul_zero,mul_zero,add_zero] at b
  exact b.congr_fun (sym_drive _ _ _)

end Hex

end LJ.Rigid
end
