import LJ.Rows
import LJ.FarConvex

/-! Two complementary layer heights can be decoupled by convexity. -/
noncomputable section
namespace LJ
open Real Filter Finset Theta

theorem Theta.Valid.full {P : Plane} {f : ℝ → ℝ} (hv : Valid P f)
    (x y z a : ℝ) (ha : 0 < a) (he : z^2 = a^2) (hs : Summable (P.item x y z)) :
    -(π/P.area) * f a ≤ P.sum x y z := by
  have ht : Tendsto (fun I : Finset ℤ => I ×ˢ I) atTop (atTop : Filter (Finset Row)) := by
    apply tendsto_atTop.mpr
    intro F
    filter_upwards [eventually_ge_atTop (F.image Prod.fst ∪ F.image Prod.snd)] with I hi
    intro r hr
    exact mem_product.mpr ⟨hi (mem_union_left _ (mem_image_of_mem _ hr)),
      hi (mem_union_right _ (mem_image_of_mem _ hr))⟩
  apply ge_of_tendsto (hs.hasSum.comp ht)
  apply Eventually.of_forall
  intro I
  simp only [Function.comp_apply,sum_product,Plane.item,he]
  exact hv x y a ha I

theorem two_point {f : ℝ → ℝ} (h : ConvexOn ℝ (Set.Ici heightMin) f)
    {x y u v : ℝ} (hx : heightMin ≤ x) (hy : heightMin ≤ y)
    (hs : u + v = x + y) (ha : min x y ≤ u) (hb : min x y ≤ v) :
    f u + f v ≤ f x + f y := by
  wlog he : x ≤ y
  · rw [add_comm (f x)]
    exact this h hy hx (hs.trans (add_comm _ _)) (min_comm x y ▸ ha)
      (min_comm x y ▸ hb) (le_of_not_ge he)
  rw [min_eq_left he] at ha hb
  rcases he.eq_or_lt with e|e
  · rw [show u = x by linarith,show v = y by linarith]
  let p := (v-x)/(y-x)
  let q := (u-x)/(y-x)
  have hd := sub_pos.mpr e
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hb) hd.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ha) hd.le
  have ht : p+q = 1 := by unfold p q; field_simp;linarith
  have hu := h.2 (show x ∈ Set.Ici heightMin from hx) (show y ∈ Set.Ici heightMin from hy) hp hq ht
  have hv := h.2 (show x ∈ Set.Ici heightMin from hx) (show y ∈ Set.Ici heightMin from hy)
    hq hp ((add_comm _ _).trans ht)
  simp only [smul_eq_mul] at hu hv
  have e₁ : p*x+q*y = u := by
    unfold p q
    field_simp
    linear_combination x * hs
  have e₂ : q*x+p*y = v := by
    unfold p q
    field_simp
    linear_combination x * hs
  rw [e₁] at hu
  rw [e₂] at hv
  nlinarith only [hu,hv,congrArg (fun t => t*(f x+f y)) ht]

namespace Stack
variable (S : Stack)

theorem shift_z (m : ℤ) :
    S.shift m 2 = (↑(m/2) : ℝ)*(S.A.g+S.B.g)+↑(m%2)*S.A.g := by
  rcases Int.emod_two_eq_zero_or_one m with h|h <;>
    simp [shift,period_z,h,sgn]

theorem paired_z (n : ℕ) :
    let z := S.shift n 2
    let t := -S.shift (-(n:ℤ)) 2
    z + t = n*S.A.g + n*S.B.g ∧
    min (n*S.A.g) (n*S.B.g) ≤ z ∧ min (n*S.A.g) (n*S.B.g) ≤ t := by
  simp only [shift_z]
  have hi : (↑((n:ℤ)/2):ℝ)*2 + ↑((n:ℤ)%2) = n := by exact_mod_cast (by omega :
    (n:ℤ)/2*2 + (n:ℤ)%2 = n)
  have hk : (↑((n:ℤ)/2):ℝ) ≥ 0 := by exact_mod_cast (by omega : (n:ℤ)/2 ≥ 0)
  rw [show -(n:ℤ)/2 = (n:ℤ)/2 - n by omega,show -(n:ℤ)%2=(n:ℤ)%2 by omega]
  push_cast
  constructor
  · ring
  have hl : (↑((n:ℤ)/2):ℝ) ≤ n := by exact_mod_cast (by omega : (n:ℤ)/2 ≤ n)
  rcases le_total S.A.g S.B.g with e|e
  · rw [min_eq_left (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n))]
    constructor <;> nlinarith only [mul_nonneg hk (sub_nonneg.mpr e),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr e),congrArg (fun t => t*S.A.g) hi]
  rw [min_eq_right (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n))]
  constructor <;> nlinarith only [mul_nonneg hk (sub_nonneg.mpr e),
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr e),congrArg (fun t => t*S.A.g) hi]

theorem large_z (A : Cap) {n : ℕ} (hn : 2 ≤ n) : heightMin ≤ n*A.g := by
  have he : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold heightMin
  nlinarith [A.low,A.gp]

variable {S} {C : Cell}
theorem Represents.paired (h : S.Represents C) {f : ℝ → ℝ} (hv : Valid S.P f)
    (hc : ConvexOn ℝ (Set.Ici heightMin) f) {n : ℕ} (hn : 2 ≤ n) :
    -(π/S.P.area) * (f (n*S.A.g) + f (n*S.B.g)) ≤
      S.layerSum n + S.layerSum (-(n:ℤ)) := by
  have h₁ := large_z S.A hn
  have h₂ := large_z S.B hn
  obtain ⟨e,ha,hb⟩ := S.paired_z n
  have hp : 0 < min (n*S.A.g) (n*S.B.g) :=
    lt_of_lt_of_le (by norm_num [heightMin]) (le_min h₁ h₂)
  have h₃ := hv.full _ _ _ _ (hp.trans_le ha) rfl (h.atLayer n)
  have h₄ := hv.full _ _ _ _ (hp.trans_le hb) (neg_sq _).symm (h.atLayer (-(n:ℤ)))
  have h₅ := two_point hc h₁ h₂ e ha hb
  have he := mul_le_mul_of_nonpos_left h₅ (neg_nonpos.mpr (div_pos pi_pos S.P.area_pos).le)
  rw [mul_add _ (f (S.shift n 2))] at he
  simp only [layerSum, layerTerm_eq]
  exact he.trans (add_le_add h₃ h₄)

end Stack
end LJ
end
