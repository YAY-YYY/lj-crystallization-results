import LJ.Summation
import LJ.Congruence

/-! Scaling and optimization for the full two-site class. -/
noncomputable section
namespace LJ
abbrev Pos := {a : ℝ // 0 < a}

def one : Pos := ⟨1, by norm_num⟩

def dil (a : Pos) : E ≃L[ℝ] E :=
  (LinearEquiv.smulOfUnit (M := E) (Units.mk0 a.val a.property.ne')).toContinuousLinearEquiv

@[simp] theorem dil_apply (a : Pos) (x : E) : dil a x = a.val • x := rfl

namespace Cell
variable (C : Cell)

def scale (a : Pos) : Cell where
  B := C.B.trans (dil a)
  d := dil a C.d
  disjoint n h := C.disjoint n ((dil a).injective h)

@[simp] theorem pt_scale (a : Pos) (s : Site) : (C.scale a).pt s = a.val • C.pt s := by
  simp only [pt, lat, scale, ContinuousLinearEquiv.trans_apply, dil_apply, smul_add]
  split <;> simp

theorem points_scale (a : Pos) : (C.scale a).points = dil a '' C.points := by
  rw [points, points, ← Set.range_comp]
  exact congrArg _ (funext (fun s => C.pt_scale a s))

@[simp] theorem scale_one : C.scale one = C := by
  have he : dil one = ContinuousLinearEquiv.refl ℝ E := by
    ext x i
    simp [one]
  simp [scale, he]
  rfl

@[simp] theorem radius_scale (a : Pos) (s : Site) :
    (C.scale a).radius s = a.val * C.radius s := by
  rw [radius, pt_scale, norm_smul, Real.norm_eq_abs, abs_of_pos a.property, radius]

theorem S_scale (a : Pos) (p : ℕ) : (C.scale a).S p = C.S p / a.val ^ p := by
  rw [S, S, ← tsum_div_const]
  apply tsum_congr
  intro s
  unfold term
  rw [radius_scale, mul_pow, mul_comm, div_mul_eq_div_div]

def best : Pos :=
  ⟨(C.S 12 / C.S 6)^((↑(6:ℕ) : ℝ)⁻¹),
    Real.rpow_pos_of_pos (div_pos (C.S_pos (by decide)) (C.S_pos le_rfl)) _⟩

def optimum := -(C.S 6)^2 / (2*C.S 12)
def normalized := C.scale C.best

theorem best_pow : C.best.val^6 = C.S 12 / C.S 6 :=
  Real.rpow_inv_natCast_pow (div_pos (C.S_pos (by decide)) (C.S_pos le_rfl)).le (by decide)

theorem scaling_gap (a : Pos) :
    (C.scale a).energy - C.optimum =
      C.S 12 / 2 * (1 / a.val^6 - C.S 6 / C.S 12)^2 := by
  have h₁ := C.S_pos (p := 12) (by decide)
  have h₂ := a.property
  rw [energy, S_scale, S_scale, optimum, show a.val^12 = (a.val^6)^2 by ring]
  field_simp
  ring

theorem optimum_le_scaled (a : Pos) : C.optimum ≤ (C.scale a).energy := by
  rw [← sub_nonneg, scaling_gap]
  have hp := C.S_pos (p := 12) (by decide)
  positivity

theorem optimum_le : C.optimum ≤ C.energy := by simpa using C.optimum_le_scaled one

theorem scale_eq_iff (a : Pos) : (C.scale a).energy = C.optimum ↔ a = C.best := by
  have h := C.S_pos (p := 12) (by decide)
  have h' := C.S_pos (p := 6) le_rfl
  have ha := a.property
  rw [← sub_eq_zero, scaling_gap, mul_eq_zero,
    or_iff_right (div_pos h (by norm_num : (0 : ℝ) < 2)).ne', sq_eq_zero_iff, sub_eq_zero,
    div_eq_div_iff (pow_pos ha 6).ne' h.ne', one_mul, mul_comm (C.S 6),
    eq_comm, ← eq_div_iff h'.ne']
  rw [← best_pow, pow_left_inj₀ ha.le C.best.property.le (by decide)]
  exact Subtype.ext_iff.symm

@[simp] theorem normalized_energy : C.normalized.energy = C.optimum :=
  (C.scale_eq_iff _).mpr rfl

theorem normalized_S : C.normalized.S 12 = C.normalized.S 6 ∧
    C.normalized.S 6 = -2 * C.optimum := by
  have h := C.S_pos (p := 12) (by decide)
  have h' := C.S_pos (p := 6) le_rfl
  rw [normalized, S_scale, S_scale, optimum, show C.best.val^12 = (C.best.val^6)^2 by ring,
    best_pow]
  constructor <;> field_simp <;> ring

theorem energy_eq_optimum_iff : C.energy = C.optimum ↔ C.S 12 = C.S 6 := by
  have h := C.S_pos (p := 12) (by decide)
  rw [energy, optimum]
  constructor
  · intro he
    field_simp at he
    have hs : (C.S 12 - C.S 6)^2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro he
    rw [← he]
    field_simp
    ring

theorem normalized_eq (h : C.energy = C.optimum) : C.normalized = C := by
  have e : one = C.best := (C.scale_eq_iff one).mp (by simpa using h)
  rw [normalized, ← e, scale_one]

theorem unique_scale : ∃! a : Pos, ∀ b : Pos, (C.scale a).energy ≤ (C.scale b).energy := by
  refine ⟨C.best, fun b => ?_, fun a ha => ?_⟩
  · rw [(C.scale_eq_iff _).mpr rfl]
    exact C.optimum_le_scaled _
  · exact (C.scale_eq_iff _).mp (le_antisymm ((ha C.best).trans C.normalized_energy.le)
      (C.optimum_le_scaled _))

end Cell
end LJ
end
