import LJ.SepShort

/-! Scaling the potential and the projected force at a shortest edge. -/
noncomputable section
namespace LJ.Stability.Bond
open Finset Filter
open scoped Classical RealInnerProductSpace


def K : ℝ := 19.0129699695

theorem K_pos : 0 < K := by norm_num [K]

def demand (κ r s : ℝ) : ℝ :=
  12 * s * (κ/r^7 - 1/r^13) - K*(1/r^12 - 2*κ/r^6)

def cosine (z n : E) : ℝ := ⟪z,n⟫ / ‖z‖

def pay (κ : ℝ) (n z : E) := demand κ ‖z‖ (cosine z n)

theorem cosine_le {z n : E} (hn : ‖n‖ = 1) (hz : 0 < ‖z‖) :
    |cosine z n| ≤ 1 := by
  have h := abs_real_inner_le_norm z n
  rw [cosine,abs_div,abs_of_pos hz,div_le_iff₀ hz]
  simpa only [hn,mul_one,one_mul] using h

theorem cosine_anchor {n : E} (hn : ‖n‖ = 1) : cosine (d • n) n = 1 := by
  rw [cosine,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,hn,Real.norm_eq_abs,
    abs_of_pos d_pos,one_pow,mul_one,div_self d_pos.ne']

theorem demand_mono {κ r s : ℝ} (hk : κ ≤ 1) (hr : d ≤ r) (hs : -1 ≤ s) :
    demand κ r s ≤ demand 1 r s := by
  have hp := d_pos.trans_le hr
  have hh : 0 ≤ 12*s + 2*K*r := by unfold d at hr; unfold K; linarith
  have he : demand 1 r s - demand κ r s = (1-κ)*(12*s + 2*K*r)/r^7 := by
    unfold demand
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr hk) hh)
    (pow_nonneg hp.le _))

theorem pay_mono {κ : ℝ} {n z : E} (hn : ‖n‖ = 1) (hk : κ ≤ 1) (hz : d ≤ ‖z‖) :
    pay κ n z ≤ pay 1 n z :=
  demand_mono hk hz (abs_le.mp (cosine_le hn (d_pos.trans_le hz))).1

theorem pay_scale {l : ℝ} (hl : 0 < l) (n : E) {z : E} (hz : 0 < ‖z‖) :
    pay (l^6) n z = l^13 * pull (l • z) n - K*l^12 * V ‖l • z‖ := by
  rw [pay,demand,cosine,pull,V,norm_smul,Real.norm_eq_abs,abs_of_pos hl,real_inner_smul_left]
  field_simp
  ring

theorem quad_low {A C B : ℝ} (hp : 0 < A) (he : B^2 ≤ 4*A*C) (κ : ℝ) :
    0 ≤ A*κ^2 - B*κ + C := by
  apply (mul_le_mul_iff_of_pos_left (show 0 < 4*A by positivity)).mp
  linarith only [sq_nonneg (2*A*κ - B),he]

theorem anchor_low {b : ℝ} (hb : 8.7 ≤ b) {n : E} (hn : ‖n‖ = 1) (κ : ℝ) :
    792.8 ≤ K*b*κ^2 - 1/10 - pay κ n (d • n) := by
  rw [pay,cosine_anchor hn,norm_smul,Real.norm_eq_abs,abs_of_pos d_pos,hn,mul_one,demand]
  have h := quad_low (A:=K*8.7) (B:=12/d^7 + 2*K/d^6)
    (C:=12/d^13 + K/d^12 - 1/10 - 792.8) (by norm_num [K]) (by norm_num [K,d]) κ
  have hk : 0 ≤ K*(b-8.7)*κ^2 :=
    mul_nonneg (mul_nonneg K_pos.le (sub_nonneg.mpr hb)) (sq_nonneg _)
  linear_combination h + hk

end LJ.Stability.Bond
end
