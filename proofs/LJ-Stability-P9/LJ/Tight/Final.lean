import LJ.Tight.Certificate
import LJ.Separation

/-! The first table rules out r < .762, so the quadratic in the second
table only needs the range κ ≥ .992, where κ = (r/.763)^6. -/
noncomputable section
namespace LJ.Stability
open Finset

theorem first_clearance {b : ℝ} (hb : 8.87 ≤ b) (S : Bond.Refined.Short b) :
    0.762 ≤ ‖S.y-S.x‖ := by
  by_contra! hs
  let P : Bond.Short b := ⟨S.X,S.x,S.y,S.hx,S.hy,S.hp,hs,S.hs,S.hr,S.hf⟩
  obtain ⟨n,Y,κ,hy,hk,he⟩ := Bond.scaled P
  rw [← sum_erase_add Y _ hy.anchor] at he
  have hu : (∑ z ∈ Y.erase (Bond.d • n), Bond.pay κ n z) ≤ 792.8 :=
    le_trans (sum_le_sum fun z hz =>
      Bond.pay_mono hy.unit hk (hy.radial _ (mem_erase.mp hz).2))
      (Bond.Cert.table_budget n Y hy)
  linarith only [Bond.anchor_low (show 8.7 ≤ b by linarith) hy.unit κ,he,hu]

theorem reduce_to_sep763 {b : ℝ} (hb : 8.87 ≤ b)
    (h : ∀ X : Finset E, Sep 0.763 X → -(X.card:ℝ)*b ≤ energy X) :
    ∀ X : Finset E, -(X.card:ℝ)*b ≤ energy X :=
  Bond.Refined.reduce_if Bond.Refined.Cert.table_budget hb (first_clearance hb) h

end LJ.Stability
end
