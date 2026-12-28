import LJ.AxialCert
import LJ.Extremes

/-! Unconditional optimality and unique equality within the entire HCP family. -/
noncomputable section
namespace LJ
open Set

theorem unique_axial :
    ∃ b ∈ Ioo (502/1000) (728/1000), stat b = 0 ∧ axial b ≤ axial (667/1000) ∧
      ∀ x, 0 < x → x ≠ b → axial b < axial x := by
  apply axial_min (u := 1043/1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) AxialCert.trial _ _ AxialCert.positive
    (AxialCert.right _ ⟨le_rfl,by norm_num⟩) AxialCert.slope AxialCert.right
  · intro x hx he
    rcases le_total x (80/1000) with h|h
    · exact left_end hx h (by norm_num) AxialCert.smallBound
    exact AxialCert.outer _ ⟨h,he⟩
  · intro x hx
    exact right_end (by norm_num) hx (by norm_num) AxialCert.largeBound

theorem unique_height :
    ∃ h : Pos, (hcp h).optimum < -(171/20) ∧
      ∀ h' : Pos, h' ≠ h → (hcp h).optimum < (hcp h').optimum := by
  obtain ⟨b, hb, _, he, hu⟩ := unique_axial
  let h := height ⟨b, lt_trans (by norm_num : (0:ℝ) < 502/1000) hb.1⟩
  have hsq : h.val^2 = b := height_sq _
  have ho : (hcp h).optimum = axial b := by rw [← axial_hcp, hsq]
  refine ⟨h, ho.trans_lt (he.trans_lt AxialCert.trial), fun h' hne => ?_⟩
  rw [ho, ← axial_hcp]
  apply hu _ (pow_pos h'.property 2)
  intro e
  exact hne (Subtype.ext ((pow_left_inj₀ h'.property.le h.property.le (by decide : 2 ≠ 0)).mp
    (e.trans hsq.symm)))

def BestHCP (p : Pos × Pos) := ∀ t : Pos × Pos, t ≠ p →
  (H p.1 p.2).energy < (H t.1 t.2).energy

theorem bestHCP_le {p : Pos × Pos} (hp : BestHCP p) (a h : Pos) :
    (H p.1 p.2).energy ≤ (H a h).energy := by
  rcases eq_or_ne (a,h) p with e|e
  · subst p; exact le_rfl
  exact (hp (a,h) e).le

/-- Both parameters vary in the positive reals. -/
theorem hcp_unique : ∃! p : Pos × Pos, BestHCP p := by
  obtain ⟨h, _, hh⟩ := unique_height
  let p := ((hcp h).best,h)
  have hp : BestHCP p := by
    rintro ⟨a,g⟩ hne
    change (hcp h).normalized.energy < ((hcp g).scale a).energy
    rw [Cell.normalized_energy]
    rcases eq_or_ne g h with e|e
    · subst g
      apply lt_of_le_of_ne ((hcp h).optimum_le_scaled a)
      intro ha
      exact hne (Prod.ext (((hcp h).scale_eq_iff a).mp ha.symm) rfl)
    exact (hh g e).trans_le ((hcp g).optimum_le_scaled a)
  refine ⟨p,hp, fun q hq => ?_⟩
  by_contra e
  exact (not_le.mpr (hp q e)) (bestHCP_le hq _ _)

theorem bestHCP_scale {p : Pos × Pos} (hp : BestHCP p) : p.1 = (hcp p.2).best := by
  apply ((hcp p.2).scale_eq_iff p.1).mp
  exact le_antisymm ((bestHCP_le hp _ p.2).trans (hcp p.2).normalized_energy.le)
    ((hcp p.2).optimum_le_scaled p.1)

end LJ
end
