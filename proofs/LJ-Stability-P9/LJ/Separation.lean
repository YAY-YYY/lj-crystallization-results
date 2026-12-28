import LJ.SepCertificate

/-! Unconditional reduction of the finite-sample bound to .762-separated samples. -/
noncomputable section
namespace LJ.Stability

/-- The separation step works uniformly for every target b ≥ 8.7. -/
theorem reduce_to_sep_87 {b : ℝ} (hb : 8.7 ≤ b)
    (h : ∀ X : Finset E, Sep 0.762 X → -(X.card:ℝ)*b ≤ energy X) :
    ∀ X : Finset E, -(X.card:ℝ)*b ≤ energy X :=
  Bond.reduce_if Bond.Cert.table_budget hb h

/-- Standard interface for the current energy certificate. -/
theorem reduce_to_sep {b : ℝ} (hb : 8.85 ≤ b)
    (h : ∀ X : Finset E, Sep 0.762 X → -(X.card:ℝ)*b ≤ energy X) :
    ∀ X : Finset E, -(X.card:ℝ)*b ≤ energy X :=
  reduce_to_sep_87 (by linarith) h

end LJ.Stability
end
