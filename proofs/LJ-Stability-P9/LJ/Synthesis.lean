import LJ.Triangle

/-! From the positive definite radial kernel and the cyclic Gram bound
to the energy inequality, with every scale and the diagonal term explicit. -/
noncomputable section
namespace LJ.Stability
open Finset LJ.IP

theorem star_bound {A : Star} {K : ℝ → ℝ} {H L d b : ℝ}
    (hC : Cyclic A.C d) (hK : NonnegSum K)
    (hH : 0 < H) (hL : 0 < L)
    (h : ∀ r, d ≤ r → K r + H * A.fee r ≤ L * V r)
    (hdiag : K 0 + H * A.price ≤ 2*L*b) (X : Finset E) (hX : Sep d X) :
    -(X.card:ℝ)*b ≤ energy X := by
  let W (r : ℝ) := (K r - L * V r) / H
  have hm : pairs X W ≤ X.card * A.price := by
    apply separated_bound hX hC
    intro x hx
    apply A.local_bound X hx
    intro y hy hxy
    rw [show W ‖x-y‖ = _ from rfl,← sub_neg_eq_add,sub_nonpos]
    apply (div_le_iff₀ hH).mpr
    linarith [h ‖x-y‖ (hX _ hx _ hy hxy)]
  have he : H*pairs X W = pairs X K - L*pairs X V := by
    simp only [pairs,row,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : x = y
    · simp [hx]
    · simp only [hx,if_false,W]
      field_simp
  have h1 := mul_le_mul_of_nonneg_left hm hH.le
  rw [he] at h1
  have h2 := diagonal hK X
  have h3 := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg X.card)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L)
  unfold energy
  linarith

end LJ.Stability

namespace LJ.Tri.Data
open LJ.Stability LJ.IP
variable {A : Data}

noncomputable def costInt (A : Data) := A.gram 0 A.refIndex A.refIndex

theorem price_exact : A.star.price = (A.costInt:ℝ) := by
  simp only [Star.price,star,costInt,gram,cast_isum,Int.cast_mul,pow_two]

theorem Certified.energy_bound (h : A.Certified)
    {p : Poly} {s : ℝ} {H L : ℤ} {b : ℝ}
    (h0 : 0 < A.start) (hH : 0 < H) (hL : 0 < L)
    (hp : ∀ t, 0 ≤ t → 0 ≤ ev p t)
    (hR : ∀ r, A.start ≤ r → K p 0 (r/s) + H*A.star.fee r ≤ L*V r)
    (hdiag : ((atZero p 0 + H*A.costInt:ℤ):ℝ) ≤ 2*L*b)
    (X : Finset E) (hX : Sep A.start X) :
    -(X.card:ℝ)*b ≤ energy X := by
  refine star_bound (h.cyclic h0) (K_posSum hp s)
    (Int.cast_pos.mpr hH) (Int.cast_pos.mpr hL) hR ?_ X hX
  rw [zero_div,K_zero,price_exact]
  push_cast at hdiag
  exact hdiag

end LJ.Tri.Data
end
