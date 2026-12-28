import LJ.Double.Collect
import LJ.Edge.Discount

/-! The extra payment depends on the short pair, which may be unrelated
to the edge about which the circle was drawn. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace


def relief (o : Offer) : ℝ := if o.b = 0 then 0 else 0.09
def loss (X : Finset E) (o : Offer) (x y : E) :=
  ∑ u ∈ X, ∑ v ∈ X, errorTerm o x y u v

variable {X : Finset E} {o : Offer} {n k a b : ℕ} {zs : List Step}
  {x y : E}

theorem Permit.oriented (h : Permit o n k a b zs) (hs : Sep d X)
    (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) :
    o.ramp.val (‖x-y‖^2) * (∑ z ∈ (X.erase x).erase y, P o.α o.β ‖x-y‖ ‖x-z‖ ‖y-z‖)
      ≤ o.ramp.val (‖x-y‖^2)*(cost o.α o.β ‖x-y‖ - 0.09) + loss X o x y := by
  have ho := observer_orbit o.α o.β x y
  have hm := mean_deficit hs ho h.chord
  have hi : y ∈ X.erase x := mem_erase.mpr ⟨Ne.symm ne,hy⟩
  rw [avg_deficit,← sum_erase_add X _ hx,← sum_erase_add (X.erase x) _ hi,
    funext (signal_start o.α o.β x y),funext (signal_finish o.α o.β x y),avg_const,avg_const] at hm
  have he : (∑ z ∈ (X.erase x).erase y, P o.α o.β ‖x-y‖ ‖x-z‖ ‖y-z‖) =
      ∑ z ∈ (X.erase x).erase y, avg (signal o.α o.β x y z) :=
    sum_congr rfl fun z _ => (signal_mean o.α o.β ne z).symm
  have hl : loss X o x y = o.ramp.val (‖x-y‖^2) *
      avg (fun θ => paid X (observer o.α o.β x y θ)) := by
    rw [avg_paid ho.cont]
    simp only [mul_sum,loss,errorTerm]
  rw [he,cost,hl,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Ramp.val_nonneg _ _)
  linarith only [hm]

theorem Permit.relief_eq (h : Permit o n k a b zs) : relief o = 0.09 := by
  have he : o.b ≠ 0 := by
    intro hz
    have hc := h.chord
    norm_num [d,Offer.β,hz] at hc
  exact if_neg he

theorem Permit.symmetric (h : Permit o n k a b zs) (hs : Sep d X)
    (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) :
    (∑ z ∈ (X.erase x).erase y, (o.budget relief).side ‖x-y‖ ‖x-z‖ ‖y-z‖) ≤
      (o.budget relief).charge ‖x-y‖ + 10^30*((loss X o x y + loss X o y x)/2) := by
  have h1 := h.oriented hs hx hy ne
  have h2 := h.oriented hs hy hx ne.symm
  rw [norm_sub_rev y x,erase_right_comm] at h2
  simp only [Offer.budget,Offer.payment,price,← mul_sum,← sum_div,sum_add_distrib,h.relief_eq]
  linarith only [h1,h2]

theorem Permit.edge (h : Permit o n k a b zs) (hs : Sep d X)
    (hx : x ∈ X) (hy : y ∈ X) :
    (∑ z ∈ X, corner (o.budget relief).side x y z) ≤
      (if x = y then 0 else (o.budget relief).charge ‖x-y‖) +
      10^30*((loss X o x y + loss X o y x)/2) := by
  by_cases ne : x = y
  · subst y
    have hp : 0 ≤ loss X o x x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => error_nn _ _ _ _ _
    simp only [corner,true_or,if_true,sum_const_zero,zero_add]
    positivity
  rw [if_neg ne,← sum_erase_add X _ hx,← sum_erase_add (X.erase x) _ (mem_erase.mpr ⟨Ne.symm ne,hy⟩)]
  have he : (∑ z ∈ (X.erase x).erase y, corner (o.budget relief).side x y z) =
      ∑ z ∈ (X.erase x).erase y, (o.budget relief).side ‖x-y‖ ‖x-z‖ ‖y-z‖ := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hyz,hxz⟩ := mem_erase.mp hz
    simp [corner,ne,hyz.symm,(mem_erase.mp hxz).1]
  rw [he]
  simpa only [corner,ne,or_true,true_or,if_true,add_zero] using h.symmetric hs hx hy ne

end LJ.Double
end
