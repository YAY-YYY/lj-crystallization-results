import LJ.Near

/-! The ten Gram coefficients of an arbitrary two-layer deformation and its exact squared-length formula. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open scoped RealInnerProductSpace

structure Chart where
  U : E
  V : E
  T : E
  W : E
  u₀ : 0 < U 0
  u₁ : U 1 = 0
  u₂ : U 2 = 0
  v₁ : 0 < V 1
  v₂ : V 2 = 0
  t₂ : 382/1000 < T 2

namespace Chart
variable (B : Chart)

def site (m : Kind) (s : Site) :=
  x m s • B.U + y m s • B.V + layer s • B.T + flag s • B.W

def strain (m : Kind) (X L : ℝ) : Dev :=
  let t := (‖B.U‖^2+‖B.V‖^2/κ m)/2-X
  ⟨t,‖B.T‖^2+‖B.W‖^2-L+c m*X+c m*t,
    (‖B.U‖^2-‖B.V‖^2/κ m)/2,⟪B.U,B.V⟫/κ m,
    ⟪B.U,B.T⟫,⟪B.V,B.T⟫/κ m,⟪B.U,B.W⟫,⟪B.V,B.W⟫/κ m,⟪B.T,B.W⟫,‖B.W‖^2⟩

theorem site_sq (m : Kind) (X L : ℝ) (s : Site) :
    ‖B.site m s‖^2 = lengthSq m X L (B.strain m X L) s := by
  simp only [site,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,flag_sq,lengthSq,Q,diff,D,strain,ρ]
  by_cases h : m = .sq <;> simp only [κ,h,if_true,if_false] <;> ring

theorem U_sq (m : Kind) (X L : ℝ) :
    ‖B.U‖^2 = X+(B.strain m X L).t+(B.strain m X L).f := by
  simp only [strain]; ring

theorem V_sq (m : Kind) (X L : ℝ) :
    ‖B.V‖^2 = κ m*(X+(B.strain m X L).t-(B.strain m X L).f) := by
  simp only [strain]
  have h := κ_pos m
  field_simp
  ring

theorem UV (m : Kind) (X L : ℝ) :
    ⟪B.U,B.V⟫ = κ m*(B.strain m X L).g := (mul_div_cancel₀ _ (κ_pos m).ne').symm

end Chart

end LJ.Rigid
end
