import LJ.Double.Many

/-! A low deficit with two active points forces the observer into the
smaller ball. Both parts of the payment then contribute. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

variable {X : Finset E} {x y v : E}

theorem pair_deficit (he : active X v = {x,y}) (hn : x ≠ y) :
    d^2 * deficit X v = 4*‖v-mid x y‖^2 + ‖x-y‖^2 - d^2 := by
  have h := deficit_eq X v
  rw [he] at h
  simp [second,hn,D] at h
  have hm := midpoint_sq x y v
  rw [norm_sub_rev v x,norm_sub_rev v y] at hm
  unfold mid
  linarith only [hm,h]

theorem pair_charge (hn : x ≠ y) (h : ‖v-mid x y‖ ≤ 0.162) :
    paid {x,y} v = near ‖x-y‖ := by
  have h' : ‖v-mid x y‖ ≤ 0.381 := h.trans (by norm_num)
  have he : paid {x,y} v = item v x y + item v y x := by
    have hxx : item v x x = 0 := by simp [item]
    have hyy : item v y y = 0 := by simp [item]
    simp [paid,hn,hxx,hyy]
  rw [he,item_symm v y x,item,if_neg hn,hit,hit,if_pos h,if_pos h',extra]
  ring

theorem two (hs : Sep d X) (hk : (active X v).card = 2) :
    0.18 ≤ deficit X v + paid X v := by
  rcases le_or_gt 0.18 (deficit X v) with hw|hw
  · exact hw.trans (le_add_of_nonneg_right (paid_nn _ _))
  obtain ⟨x,y,hn,he⟩ := card_eq_two.mp hk
  have hs' := active_sub X v
  rw [he] at hs'
  have hxy := pow_le_pow_left₀ d_pos.le (hs _ (hs' (by simp : x ∈ ({x,y} : Finset E)))
    _ (hs' (by simp : y ∈ ({x,y} : Finset E))) hn) 2
  have eq := pair_deficit he hn
  have ht : ‖v-mid x y‖ ≤ 0.162 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have hu := mul_lt_mul_of_pos_left hw (pow_pos d_pos 2)
    unfold d at hu hxy eq
    linarith only [eq,hu,hxy]
  have hp := paid_mono hs' v
  rw [pair_charge hn ht] at hp
  have ha := (le_max_right 0 (1.18-‖x-y‖^2/d^2)).trans hp
  rw [sub_le_comm,le_div_iff₀ (pow_pos d_pos 2)] at ha
  apply le_of_mul_le_mul_left _ (pow_pos d_pos 2)
  linarith only [ha,eq,sq_nonneg ‖v-mid x y‖]

end LJ.Double
end
