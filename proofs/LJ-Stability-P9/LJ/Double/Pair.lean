import LJ.Double.Two

/-! A chord of squared length 0.18 d² supplies a mean discount of .09.
The proof includes arbitrary coincidences between centers and endpoints. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

variable {X : Finset E} {v w x y : E}

theorem unless_single (hs : Sep d X) (hk : (active X v).card ≠ 1) :
    0.18 ≤ deficit X v + paid X v := by
  by_cases h0 : (active X v).card = 0
  · rw [deficit_of_zero h0]
    linarith only [paid_nn X v]
  by_cases h2 : (active X v).card = 2
  · exact two hs h2
  exact many hs (by omega)

theorem single_deficit (he : active X v = {x}) :
    D * deficit X v = ‖x-v‖^2 := by
  rw [deficit_eq,he]
  simp [second]

theorem single_gap (hs : Sep d X) (hx : x ∈ X) (hy : y ∈ X)
    (hc : ‖v-w‖^2 = 0.18*d^2) : ‖v-w‖ ≤ ‖x-v‖+‖y-w‖ := by
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
  by_cases he : x = y
  · subst y
    simpa only [dist_comm v x] using dist_triangle v x w
  have ht : 2 * dist v w ≤ d := by
    apply le_of_sq_le_sq _ d_pos.le
    rw [dist_eq_norm,mul_pow,hc]
    norm_num [d]
  have h := hs x hx y hy he
  rw [← dist_eq_norm] at h
  have hh := dist_triangle v w y
  rw [dist_comm w y] at hh
  linarith only [dist_triangle x v y,hh,h,ht]

theorem phase_pair (hs : Sep d X) (hc : ‖v-w‖^2 = 0.18*d^2) :
    0.18 ≤ (deficit X v + paid X v) + (deficit X w + paid X w) := by
  have hv := paid_nn X v
  have hw := paid_nn X w
  by_cases ha : (active X v).card = 1
  · by_cases hb : (active X w).card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp ha
      obtain ⟨y,hy⟩ := card_eq_one.mp hb
      have he := single_gap hs (active_sub X v (hx.symm ▸ mem_singleton_self x))
        (active_sub X w (hy.symm ▸ mem_singleton_self y)) hc
      have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
      have hh' : 0.18 ≤ deficit X v + deficit X w := by
        apply le_of_mul_le_mul_left _ D_pos
        have hr : ‖v-w‖^2 = 2*0.18*D := by rw [hc,D];ring
        linarith only [single_deficit hx,single_deficit hy,hh,hr,sq_nonneg (‖x-v‖-‖y-w‖)]
      linarith only [hh',hv,hw]
    · exact (unless_single hs hb).trans (le_add_of_nonneg_left (add_nonneg (deficit_nn hs _) hv))
  · exact (unless_single hs ha).trans (le_add_of_nonneg_right (add_nonneg (deficit_nn hs _) hw))

end LJ.Double
end
