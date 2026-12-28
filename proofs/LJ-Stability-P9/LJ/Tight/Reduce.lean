import LJ.Tight.Pay

/-! A contradiction follows from just one local bound at fixed scale. -/
noncomputable section
namespace LJ.Stability.Bond.Refined
open Finset Filter
open scoped Classical RealInnerProductSpace


structure Ready (n : E) (Y : Finset E) : Prop where
  unit : ‖n‖ = 1
  anchor : d • n ∈ Y
  sep : Sep d Y
  radial : ∀ z ∈ Y, d ≤ ‖z‖

def Budget : Prop := ∀ n Y, Ready n Y → (∑ z ∈ Y.erase (d • n), pay 1 n z) ≤ 787.9

theorem scaled {b : ℝ} (S : Short b) (hL : 0.762 ≤ ‖S.y-S.x‖) :
    ∃ n Y κ, Ready n Y ∧ 0.992 ≤ κ ∧ κ ≤ 1 ∧ K*b*κ^2 - 1/10 < ∑ z ∈ Y, pay κ n z := by
  let n := dir (S.y-S.x)
  let l := ‖S.y-S.x‖/d
  let f := fun z : E => l⁻¹ • (z-S.x)
  let Y := (S.X.erase S.x).image f
  have hl : 0 < l := div_pos S.hp d_pos
  have hlu : l ≤ 1 := (div_le_one d_pos).mpr S.hd.le
  have hld : l*d = ‖S.y-S.x‖ := div_mul_cancel₀ _ d_pos.ne'
  have hi : Function.Injective f :=
    (smul_right_injective E (inv_pos.mpr hl).ne').comp sub_left_injective
  have fs (z : E) : l • f z = z-S.x := smul_inv_smul₀ hl.ne' _
  have fn (z : E) : l*‖f z‖ = ‖z-S.x‖ := by
    rw [← abs_of_pos hl,← Real.norm_eq_abs,← norm_smul,fs z]
  have hy : S.y ∈ S.X.erase S.x := mem_erase.mpr ⟨norm_sub_pos_iff.mp S.hp,S.hy⟩
  have hready : Ready n Y := by
    refine ⟨dir_unit S.hp,?_,?_,?_⟩
    · refine mem_image.mpr ⟨S.y,hy,?_⟩
      apply smul_right_injective E hl.ne'
      change l • f S.y = l • d • n
      rw [fs,smul_smul,hld]
      exact (dir_smul S.hp).symm
    · intro z hz w hw hne
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
      have h := S.hs a (mem_erase.mp ha).2 c (mem_erase.mp hc).2 (fun e => hne (congrArg _ e))
      apply (mul_le_mul_iff_of_pos_left hl).mp
      rw [hld,← abs_of_pos hl,← Real.norm_eq_abs,← norm_smul,smul_sub,fs,fs,sub_sub_sub_cancel_right]
      exact h
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      apply (mul_le_mul_iff_of_pos_left hl).mp
      rw [hld,fn]
      exact S.hs a (mem_erase.mp ha).2 S.x S.hx (mem_erase.mp ha).1
  have h6 : 0.992 ≤ l^6 :=
    le_trans (show 0.992 ≤ ((0.762:ℝ)/d)^6 by norm_num [d])
      (pow_le_pow_left₀ (div_nonneg (by norm_num) d_pos.le)
        (div_le_div_of_nonneg_right hL d_pos.le) _)
  refine ⟨n,Y,l^6,hready,h6,pow_le_one₀ hl.le hlu,?_⟩
  have ep (z : E) (hz : z ∈ S.X.erase S.x) :
      pay (l^6) n (f z) = l^13*pull (z-S.x) n - K*l^12*V ‖z-S.x‖ := by
    have hp := d_pos.trans_le (hready.radial _ (mem_image_of_mem f hz))
    rw [pay_scale hl _ hp,fs]
  unfold Y
  rw [sum_image hi.injOn,sum_congr rfl ep,sum_sub_distrib,← mul_sum,← mul_sum]
  have h1 : -(1/10) ≤ l^13 * ∑ z ∈ S.X.erase S.x, pull (z-S.x) n := by
    have hu := pow_le_one₀ hl.le hlu (n:=13)
    exact (show -(1/10) ≤ l^13 * (-(1/10)) by linarith).trans
      (mul_le_mul_of_nonneg_left S.hf (pow_nonneg hl.le _))
  have h2 := mul_lt_mul_of_pos_left S.hr (mul_pos K_pos (pow_pos hl 12))
  linear_combination h1 + h2

theorem reduce_if (u : Budget) {b : ℝ} (hb : 8.87 ≤ b)
    (hp : ∀ S : Short b, 0.762 ≤ ‖S.y-S.x‖)
    (h : ∀ X : Finset E, Sep d X → -(X.card:ℝ)*b ≤ energy X) :
    ∀ X : Finset E, -(X.card:ℝ)*b ≤ energy X := by
  intro X
  by_contra! hh
  obtain ⟨S⟩ := short_exists (by linarith : 0 < b) h ⟨X,hh⟩
  obtain ⟨n,Y,κ,hy,h6,hk,he⟩ := scaled S (hp S)
  rw [← sum_erase_add Y _ hy.anchor] at he
  have hu : (∑ z ∈ Y.erase (d • n), pay κ n z) ≤ 787.9 :=
    le_trans (sum_le_sum fun z hz => pay_mono hy.unit hk (hy.radial _ (mem_erase.mp hz).2))
      (u n Y hy)
  linarith only [anchor_low hb hy.unit h6,he,hu]

end LJ.Stability.Bond.Refined
end
