import LJ.Edge.GainPair

/-! The weighted two-point inequality, with both first moments retained. -/
noncomputable section
namespace LJ.Edge.Gain

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

def scatter (k j u t : ℝ) (M N : E) := j*u + k*t - 2*⟪M,N⟫

theorem scatter_moment {k j u t : ℝ} {M N : E}
    (hM : ‖M‖^2 ≤ k*u) (hN : ‖N‖^2 ≤ j*t) :
    ‖j • M-k • N‖^2 ≤ k*j*scatter k j u t M N := by
  rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,scatter]
  linear_combination j^2 * hM + k^2 * hN

theorem scatter_weight {k j u t : ℝ} {M N : E}
    (hM : ‖M‖^2 ≤ k*u) (hN : ‖N‖^2 ≤ j*t) (a b : ℝ) :
    a*b*scatter k j u t M N ≤ (k*a+j*b)*(a*u+b*t) := by
  have hs := sq_nonneg ‖a • M+b • N‖
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at hs
  rw [scatter]
  linear_combination a^2 * hM + b^2 * hN + hs

theorem young {K U : ℝ} {M : E} (hK : 0 < K) (hM : ‖M‖^2 ≤ K*U)
    (r s : ℝ) (δ : E) : 2*r*s*⟪M,δ⟫ ≤ s^2*U + r^2*K*‖δ‖^2 := by
  have hs := sq_nonneg ‖s • M-(r*K) • δ‖
  rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at hs
  apply (mul_le_mul_iff_of_pos_left hK).mp
  linear_combination s^2 * hM + hs

/-- R is the weighted support mismatch, W the squared chord term, and
Z the scaled weighted deficit. This form avoids any square root tests. -/
def Quad (R W Z : ℝ) : Prop := ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
  r*s*R ≤ (r+s)*(s*Z + r*W)

theorem weighted_aux {k j u t x L a b : ℝ} {M N δ : E}
    (hk : 0 < k) (hj : 0 < j) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : ‖M‖^2 ≤ k*(D*u)) (hN : ‖N‖^2 ≤ j*(D*t))
    (hx : ‖δ‖^2 = x*D)
    (hl : L*D ≤ scatter k j (D*u) (D*t) M N + k*j*‖δ‖^2 + 2*⟪j • M-k • N,δ⟫) :
    Quad (a*b*L) (k*j*a*b*x) ((k*a+j*b)*(a*u+b*t)) := by
  intro r s hr hs
  have hq := young (mul_pos hk hj) (scatter_moment hM hN) r s δ
  have hu : r*s*(L*D) ≤ (r+s)*(s*scatter k j (D*u) (D*t) M N + r*(k*j)*‖δ‖^2) := by
    linear_combination r*s * hl + hq
  rw [hx] at hu
  apply (mul_le_mul_iff_of_pos_left D_pos).mp
  linear_combination a*b * hu + (r+s)*s * scatter_weight hM hN a b

theorem weighted {X : Finset E} (hs : Sep d X) {v w : E}
    (hne : active X v ≠ active X w) (hk : 0 < (active X v).card)
    (hj : 0 < (active X w).card) {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ‖v-w‖^2 = x*D) :
    Quad (a*b*sepCount (active X v).card (active X w).card)
      ((active X v).card * ((active X w).card:ℝ) * a*b*x)
      (((active X v).card*a+(active X w).card*b)*(a*deficit X v+b*deficit X w)) := by
  apply weighted_aux (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hj) ha hb
    (moment_le hs v) (moment_le hs w) hx
  have hp := cross_lower hs (active_sub X v) (active_sub X w)
  rw [cross_expand _ _ v w] at hp
  rw [scatter,deficit_eq,deficit_eq]
  have hd := D_pos
  linear_combination D * sepCount_le hne + hp

end LJ.Edge.Gain
end
