import LJ.Cover
import LJ.Separation

/-! No assumption on the number, separation or configuration of the particles.
The same real bound works for every finite sample before taking the supremum. -/
noncomputable section
namespace LJ.Stability
open LJ.Tri Finset
open scoped Classical

structure Certificate (A : Data) (W : Axis) : Prop where
  angular : A.Certified
  radial : W.Certified A
  cutoff : A.start = 0.762
  lower : 8.85 ≤ W.value A

namespace Certificate
variable {A : Data} {W : Axis}

theorem samples (h : Certificate A W) (X : Finset E) :
    -(X.card:ℝ) * W.value A ≤ energy X := by
  refine reduce_to_sep h.lower ?_ X
  intro Y hY
  apply h.radial.separated h.angular (by rw [h.cutoff]; norm_num)
  rwa [h.cutoff]

theorem upper (h : Certificate A W) : B ≤ W.value A :=
  stability_le h.samples

theorem levels_bounded (h : Certificate A W) : BddAbove levels := by
  refine ⟨W.value A, ?_⟩
  rintro _ ⟨X,hX,rfl⟩
  exact level_le hX (h.samples X)

theorem strict (h : Certificate A W) {b : ℝ} (hb : W.value A < b)
    {X : Finset E} (hX : X.Nonempty) : -(X.card:ℝ)*b < energy X := by
  have hc := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hX)
  exact (mul_lt_mul_of_neg_left hb (neg_lt_zero.mpr hc)).trans_le (h.samples X)

/-- Unfold the energy convention. The sum is over ordered pairs, with a half
factor and with the self terms omitted. -/
theorem explicit (h : Certificate A W) {b : ℝ} (hb : W.value A < b) :
    sSup {z : ℝ | ∃ X : Finset (EuclideanSpace ℝ (Fin 3)), X.Nonempty ∧
        z = -((∑ x ∈ X, ∑ y ∈ X, if x = y then 0 else
            (1/‖x-y‖^12 - 2/‖x-y‖^6)) / 2) / X.card} < b :=
  lt_of_le_of_lt h.upper hb

end Certificate
end LJ.Stability
end
