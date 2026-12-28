import LJ.Tight.Rows

/-! Integer length units, without division by individual probe radii. -/
namespace LJ.Stability.Bond.Refined.Cert
open Finset
open scoped Classical RealInnerProductSpace


noncomputable def atom (p : Row) (x s : ℝ) :=
  let R := (p.R:ℝ)
  let U := H R x A
  let W := H R x C
  term p.u p.v p.w s (m0 C R x U W) (m1 C R x U W) (m2 C R x U W)

noncomputable def total (ps : List Row) (x s : ℝ) :=
  (ps.map fun p => atom p x s).sum

def price (p : Row) : ℤ := p.u * (768*A^2*p.R^3)
def prices (ps : List Row) : ℤ := (ps.map price).sum

theorem H_smul (R r b : ℝ) :
    H (S*R) (S*r) (S*b) = (S:ℝ)^2 * H R r b := by
  have hp : 0 ≤ (S:ℝ)^2 := sq_nonneg _
  unfold H
  rw [← mul_sub,mul_pow,mul_pow,← mul_sub,mul_max_of_nonneg _ _ hp,mul_zero]

theorem atom_smul (p : Row) (r s : ℝ) :
    atom p (S*r) s = (S:ℝ)^8 * score p.u p.v p.w ((p.R:ℝ)/S) r s := by
  let R := (p.R:ℝ)/S
  have er : (p.R:ℝ) = S*R := (mul_div_cancel₀ _ Sp.ne').symm
  unfold atom
  dsimp only
  conv_lhs => rw [er,aeq,ceq,H_smul,H_smul]
  change _ = _ * score _ _ _ R _ _
  unfold score term m0 m1 m2
  ring

theorem price_smul (p : Row) :
    (price p:ℝ) = (S:ℝ)^5 * (p.u * (768*a^2*((p.R:ℝ)/S)^3)) := by
  have hp := Sp
  rw [price,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,aeq]
  norm_num
  field_simp
  ring

theorem atom_bound {p : Row} (hp : valid p = true) {n : E} (hn : ‖n‖ = 1)
    {X : Finset E} (hs : Sep d X) (hr : ∀ z ∈ X, d ≤ ‖z‖) :
    (∑ z ∈ X, atom p (S*‖z‖) (cosine z n) / (S*‖z‖)^3) ≤ (price p:ℝ) := by
  obtain ⟨hR,hu,hw⟩ := valid_spec hp
  rw [price_smul]
  have h := mul_le_mul_of_nonneg_left (probe hR hu hw hn hs hr) (pow_pos Sp 5).le
  rw [mul_sum] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro z hz
  have hz' := d_pos.trans_le (hr z hz)
  have hp' := Sp
  rw [atom_smul,mul_pow]
  field_simp
  ring

theorem total_bound {ps : List Row} (hv : ps.all valid = true) {n : E} (hn : ‖n‖ = 1)
    {X : Finset E} (hs : Sep d X) (hr : ∀ z ∈ X, d ≤ ‖z‖) :
    (∑ z ∈ X, total ps (S*‖z‖) (cosine z n) / (S*‖z‖)^3) ≤ (prices ps:ℝ) := by
  induction ps with
  | nil => simp [prices,total]
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    have h := add_le_add (atom_bound hv.1 hn hs hr) (ih hv.2)
    simp only [prices,total,List.map_cons,List.sum_cons,Int.cast_add,add_div,sum_add_distrib]
    exact h

end LJ.Stability.Bond.Refined.Cert
