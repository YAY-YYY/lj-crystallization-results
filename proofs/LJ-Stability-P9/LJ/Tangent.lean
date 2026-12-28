import LJ.Arm

noncomputable section
namespace LJ.Tri
open Set LJ.Pack

theorem tangent (i j : Band) {a b c : ℝ} (hc : c ≤ (a+b)^2) :
    0 ≤ plane i j (a^2) (b^2) c := by
  unfold plane product
  push_cast
  have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.sum)
    (Nat.cast_nonneg (α:=ℝ) j.sum)) (sub_nonneg.mpr hc)
  nlinarith [sq_nonneg (j.sum*a-i.sum*b)]

theorem tangent_sq (i j : Band) {a b c : ℝ} (hc : 0 ≤ c) (hu : c ≤ a+b) :
    0 ≤ plane i j (a^2) (b^2) (c^2) := by
  apply tangent
  exact pow_le_pow_left₀ hc hu 2

theorem tangent_mono (i j : Band) {x y z w : ℝ} (hz : w ≤ z) :
    plane i j x y z ≤ plane i j x y w := by
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)) _

theorem radius_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ radius x :=
  mul_nonneg (by norm_num) hx

theorem radius_pos {x : ℝ} (hx : 0 < x) : 0 < radius x :=
  mul_pos (by norm_num) hx

theorem radius_mono {x y : ℝ} (h : x ≤ y) : radius x ≤ radius y :=
  mul_le_mul_of_nonneg_left h (by norm_num)

theorem radius_subadd {x y z : ℝ} (h : z ≤ x+y) : radius z ≤ radius x + radius y := by
  simpa [radius,mul_add] using radius_mono h

namespace Outer
variable (O : Outer)
theorem exists_third (x y : ℝ) (hD : 0 < O.D) {z : ℝ}
    (hz : (O.H:ℝ)^2 ≤ z)
    (hp : 0 ≤ plane O.i O.j (O.i.sq x) (O.j.sq y) z) :
    ∃ w ∈ Icc (0:ℝ) 1, 0 ≤ O.cut (x,y,w) ∧ O.third (x,y,w) = z := by
  let F := O.cut (x,y,0)
  have hf : 0 ≤ F := hp.trans (tangent_mono _ _ hz)
  have hd : 0 < (O.D:ℝ) := Nat.cast_pos.mpr hD
  have hug : (z - (O.H:ℝ)^2) * O.D ≤ F := by
    unfold F cut plane D
    unfold plane at hp
    dsimp only
    linarith
  rcases hz.eq_or_lt with he|hlt
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,hf,by simp [third,he]⟩
  have h0 := mul_pos (sub_pos.mpr hlt) hd
  have hf' := h0.trans_le hug
  let w := (z - (O.H:ℝ)^2) * O.D / F
  refine ⟨w,⟨div_nonneg h0.le hf, (div_le_iff₀ hf').mpr (by simpa using hug)⟩, hf, ?_⟩
  change (O.H:ℝ)^2 + w * F / O.D = z
  unfold w
  rw [div_mul_cancel₀ _ hf'.ne',mul_div_cancel_right₀ _ hd.ne']
  ring

end Outer
end LJ.Tri
end
