import LJ.CubicAverage

/-! Stationarity, inverse-cube control and strict separation of the two FCC descriptions. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


namespace Cubic

theorem square_norm (s : Site) : norm (square s) = FCC.R s :=
  (encode_norm (m := .sq) (by decide) s).trans (R_sq s)

theorem cubic_sum {j : ℕ} (h : 3 ≤ j) :
    HasSum (fun p => 1/norm p^j) (FCC.A j) := by
  rw [← square.hasSum_iff]
  exact (FCC.summable h).hasSum.congr_fun (fun s => by
    simp only [Function.comp_apply,square_norm,FCC.term])

theorem radial_zero : HasSum (fun p => slope (FCC.X*norm p)*norm p) 0 := by
  have h := (((cubic_sum le_rfl).mul_left (FCC.X^3)).sub
    (cubic_sum (by decide : 3 ≤ 6))).mul_left (6/FCC.X^7)
  have e : FCC.X^3*FCC.A 3 = FCC.A 6 := by rw [FCC.X_cube,div_mul_cancel₀ _ FCC.A3.ne']
  rw [e,sub_self,mul_zero] at h
  exact h.congr_fun (fun p => radial_identity _ _)

theorem fc_energy : HasSum (fun p => V (FCC.X*norm p))
    (∑' s, V (FCC.X*FCC.R s)) := by
  rw [← square.hasSum_iff]
  exact (FCC.V_summable _).hasSum.congr_fun (fun s => by simp only [Function.comp_apply,square_norm])

variable {m : Kind}

theorem budget (h : m ≠ .aba) : Budget m := by
  have e : HasSum (reciprocal m) (FCC.A 3) := ((encode m).hasSum_iff.mpr
    (cubic_sum le_rfl)).congr_fun (fun s => by simp only [Function.comp_apply,encode_norm h,reciprocal])
  exact ⟨e.summable,e.tsum_eq.trans_le (FCC.box.2.1.trans (by norm_num))⟩

theorem ref_energy (h : m ≠ .aba) : HasSum (fun s => V (Q m FCC.X FCC.X s))
    (∑' s, V (FCC.X*FCC.R s)) :=
  ((encode m).hasSum_iff.mpr fc_energy).congr_fun (fun s => by
    simp only [Function.comp_apply,encode_norm h,Q_eq])

theorem strict (h : m ≠ .aba) : -(17222/1000) < ∑' s, V (Q m FCC.X FCC.X s) := by
  rw [(ref_energy h).tsum_eq]
  exact FCC.strict _

theorem fc_range (m : Kind) : Range m FCC.X FCC.X := by
  obtain ⟨a,b⟩ := FCC.X_box
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩
  · linarith only [mul_nonneg (show 0 ≤ FCC.X-94/100 by linarith)
      (show 0 ≤ 1-c m by linarith [c_range m])]
  all_goals rw [abs_le];constructor <;> linarith

theorem equilibrium (h : m ≠ .aba) : Equilibrium m FCC.X FCC.X := by
  refine ⟨fc_range m,budget h,(ref_energy h).summable,?_⟩
  intro v hv
  have b := (drive_summable hv (fc_range m) (budget h)).hasSum
  have u := (encode m).symm.hasSum_iff.mpr b
  apply (sum_three cycle (sum_two flipB (sum_two flipA (sum_two minus u)))).unique
  have d := radial_zero.mul_left (coeff m v)
  rw [mul_zero] at d
  exact d.congr_fun (average_drive h v)

end Cubic

end LJ.Rigid
end
