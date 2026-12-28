import LJ.Smaller.Test

/-! Half-open intervals and the final ray cover the whole separated region.
Joining two regions requires only an integer comparison of their endpoints. -/
namespace LJ.Smaller
open LJ.Tri LJ.Stability LJ.Mix

variable {W : Axis} {os : List Edge.Offer} {ts : List Term} {a b c d f : ℕ}

theorem Span.join (h : Span W os ts a d (some b)) (k : Span W os ts c f none)
    (hc : 0 < d ∧ 0 < f ∧ c*d ≤ b*f) : Span W os ts a d none := by
  have he : (c:ℝ)/f ≤ (b:ℝ)/d := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hc.2.1) (Nat.cast_pos.mpr hc.1)]
    exact_mod_cast hc.2.2
  intro r hr hx
  rcases lt_or_ge ((r/W.scale)^2) ((b:ℝ)/d) with hl|hl
  · exact h r hr ⟨hx.1,fun z hz => by cases hz; exact hl⟩
  · exact k r hr ⟨he.trans hl,by simp⟩

theorem Span.fits (h : Span W os ts a d none) (hw : W.Ready)
    (hc : 0 < d ∧ a * W.s^2 ≤ 763^2 * d) : Majorizes W (Double.budget os) ts := by
  intro r hr
  have hp : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have ha : (763:ℝ) ≤ radius r := by unfold radius; linarith
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 763) ha 2
  have he : (a:ℝ)/d ≤ (763:ℝ)^2/W.S := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hc.1) (Nat.cast_pos.mpr hw.S_pos)]
    exact_mod_cast hc.2
  apply h r hp
  refine ⟨he.trans ?_,by simp⟩
  rw [div_le_iff₀' (Nat.cast_pos.mpr hw.S_pos),hw.milli]
  exact hl

end LJ.Smaller
