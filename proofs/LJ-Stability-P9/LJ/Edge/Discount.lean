import LJ.Edge.Gain
import LJ.Edge.Plan

/-! The same seven phases apply to every radius at least 0.10.
The two endpoint deductions may use either lower bound for each max. -/
namespace LJ.Edge
open LJ.Stability LJ.Stability.Bond

def saving (o : Offer) : ℤ := if 10 ≤ o.b then 16049 else 0
noncomputable def discount (o : Offer) : ℝ := (saving o:ℝ)/999995

theorem budget_valid (o : Offer) : (Offer.budget discount o).Valid d := by
  let raw : Budget := ⟨price o.α o.β, fun x => cost o.α o.β x - discount o⟩
  have h : raw.Valid d := by
    apply Budget.of_erase
    intro X hs x hx y hy hxy
    by_cases hb : 10 ≤ o.b
    · have he : 0.1225 * (d^2/2) ≤ 4*o.β^2 := by
        have hh : (10:ℝ) ≤ o.b := by exact_mod_cast hb
        unfold Offer.β d
        norm_num
        nlinarith
      have hd : discount o = 16049/999995 := by simp [discount,saving,hb]
      simp only [raw,hd]
      exact price_bound_gain_strong hs hx hy hxy _ _ he
    · have hd : discount o = 0 := by simp [discount,saving,hb]
      simp only [raw,hd,sub_zero]
      exact price_bound hs hx hy hxy _ _
  have hw := h.weight (l:=fun r => 10^30 * o.ramp.val (r^2))
    (fun r _ => mul_nonneg (by norm_num) (o.ramp.val_nonneg _))
  convert hw using 1
  simp only [Offer.budget,Offer.payment,Budget.weight,raw,mul_assoc]

theorem book_valid (os : List Offer) : (book discount os).Valid 0.762 := by
  apply Budget.valid_combine
  intro u hu
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp hu
  exact budget_valid o

namespace Rate

def flag (b : Bool) : ℤ := if b then 1 else 0
def C (o : Offer) (i j : Bool) : ℤ :=
  (999995 - saving o)*580644 - 999995*(flag i+flag j)*(580644 - 200*(o.b:ℤ)^2)
def B (o : Offer) (i j : Bool) : ℤ :=
  999995*200*(flag i*(o.a:ℤ)^2+flag j*(100-(o.a:ℤ))^2)

theorem endpoint_le (i : Bool) (a b r : ℝ) :
    (flag i:ℝ) * (1 - 2*(a^2*r^2+b^2)/d^2) ≤ endpoint a b r := by
  cases i <;> simp [flag,endpoint]

theorem cost_le (o : Offer) (r : ℝ) (i j : Bool) :
    cost o.α o.β r - discount o ≤ ((C o i j:ℝ) + B o i j * r^2)/(580644*999995) := by
  have h0 := endpoint_le i o.α o.β r
  have h1 := endpoint_le j (1-o.α) o.β r
  unfold cost discount C B
  push_cast
  unfold Offer.α Offer.β d at *
  norm_num at h0 h1 ⊢
  linarith only [h0,h1]

end Rate
end LJ.Edge
