import LJ.Double.Across
import LJ.Edge.Discount

noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

variable {X : Finset E} {o : Offer} {U : Budget} {os : List Offer} {a b : ℕ}

theorem ofValid (h : U.Valid d) : Across (plusRepair U 0 0) := by
  have he : plusRepair U 0 0 = U := by simp [plusRepair,repair,allowance]
  rw [he]
  exact fun _ hh => h.bound hh

theorem free (ho : o.b = 0) : Across (plusRepair (o.budget relief) 0 0) := by
  apply ofValid
  have eq : o.budget relief = o.budget discount := by
    simp [Offer.budget,relief,discount,saving,ho]
  rw [eq]
  exact budget_valid o

theorem nil : Across (plusRepair (book relief []) 0 0) :=
  ofValid Budget.valid_blank

def budget (os : List Offer) := plusRepair (book relief os) 3800000 16500000

theorem finish (h : Across (plusRepair (book relief os) a b))
    (ha : a ≤ 3800000) (hb : b ≤ 16500000) : Across (budget os) := by
  refine Across.extend h ?_ ?_
  · rfl
  intro t
  unfold budget plusRepair
  dsimp only
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right ?_ (extra_nn t))
    (mul_le_mul_of_nonneg_right ?_ (far_nn t))) (by norm_num))
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (by norm_num)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by norm_num)

theorem Across.dilate {q : ℝ} (hu : Across U) (hq : 1 ≤ q) : Across (U.dilate q) := by
  intro X hs
  have hp := zero_lt_one.trans_le hq
  let f : E → E := fun x => q • x
  have hi : Function.Injective f := smul_right_injective E hp.ne'
  have eq (x y : E) : ‖f x - f y‖ = q * ‖x-y‖ := by
    simp [f,← smul_sub,norm_smul,Real.norm_of_nonneg hp.le]
  have hsep : Sep d (X.image f) := by
    intro a ha b hb hn
    obtain ⟨a,haX,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hbX,rfl⟩ := mem_image.mp hb
    rw [eq]
    exact (hs _ haX _ hbX (fun g => hn (congrArg f g))).trans
      (le_mul_of_one_le_left (norm_nonneg _) hq)
  have h := hu _ hsep
  simp only [pairs,row,cone,corner,sum_image hi.injOn,hi.eq_iff,eq] at h
  exact h

end LJ.Double
end
