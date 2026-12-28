import LJ.Synthesis

/-! Coordinates in the certificate may be dilated by any real factor ≥ 1.
The threshold on the original sample is unchanged. -/
noncomputable section
namespace LJ.Stability.Star

def dilate (A : Star) (q : ℝ) : Star :=
  { A with arm := fun k i r => A.arm k i (q*r) }

variable {A : Star} {q d : ℝ}

theorem dilate_cost (hq : 0 < q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    (A.dilate q).C a b c = A.C (q*a) (q*b) (q*c) := by
  have he : angle (q*a) (q*b) (q*c) = angle a b c := by
    unfold angle; field_simp; ring
  simp only [C,dilate,dot,he]

theorem dilate_cyclic (h : Cyclic A.C d) (hd : 0 < d) (hq : 1 ≤ q) :
    Cyclic (A.dilate q).C d := by
  have hp := zero_lt_one.trans_le hq
  intro a b c ha hb hc hab hbc hca
  rw [dilate_cost hp (hd.trans_le ha) (hd.trans_le hb),
      dilate_cost hp (hd.trans_le hc) (hd.trans_le ha),
      dilate_cost hp (hd.trans_le hb) (hd.trans_le hc)]
  have hl (x : ℝ) (hx : d ≤ x) := hx.trans (le_mul_of_one_le_left (hd.le.trans hx) hq)
  apply h _ _ _ (hl _ ha) (hl _ hb) (hl _ hc)
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left hab hp.le
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left hbc hp.le
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left hca hp.le

end LJ.Stability.Star

namespace LJ.Tri.Data
open LJ.Stability LJ.IP

theorem Certified.scaled_energy {A : Data} (h : A.Certified)
    {p : Poly} {s q : ℝ} {H L : ℤ} {b : ℝ}
    (h0 : 0 < A.start) (hq : 1 ≤ q) (hH : 0 < H) (hL : 0 < L)
    (hp : ∀ t, 0 ≤ t → 0 ≤ ev p t)
    (hR : ∀ r, A.start ≤ r → K p 0 (r/s) + H*A.star.fee r ≤ L*V (r/q))
    (hdiag : ((atZero p 0 + H*A.costInt:ℤ):ℝ) ≤ 2*L*b)
    (X : Finset E) (hX : Sep A.start X) :
    -(X.card:ℝ)*b ≤ energy X := by
  have hq' := zero_lt_one.trans_le hq
  refine star_bound (K := fun r => K p 0 (r/(s/q))) (Star.dilate_cyclic (h.cyclic h0) h0 hq) (K_posSum hp (s/q))
    (Int.cast_pos.mpr hH) (Int.cast_pos.mpr hL) ?_ ?_ X hX
  · intro r hr
    have hh := hR (q*r) (hr.trans (le_mul_of_one_le_left (h0.le.trans hr) hq))
    rw [mul_div_cancel_left₀ _ hq'.ne'] at hh
    dsimp only
    rw [div_div_eq_mul_div, mul_comm r q]
    exact hh
  · change K p 0 (0/(s/q)) + H*A.star.price ≤ _
    rw [zero_div,K_zero,price_exact]
    push_cast at hdiag
    exact hdiag

end LJ.Tri.Data
end
