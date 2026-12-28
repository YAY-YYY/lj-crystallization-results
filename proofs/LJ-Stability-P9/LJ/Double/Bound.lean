import LJ.Double.Count

noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace


def totalCount (h : ℕ) : List Step → ℕ
  | [] => 0
  | z::zs => z.num h + totalCount h zs

def traceMass (X : Finset E) (o : Offer) (c : E) (r : ℝ) :=
  ∑ x ∈ X, ∑ y ∈ X, o.ramp.val (‖x-y‖^2) * reach o.α o.β r x y c

theorem summed {X : Finset E} (hs : Sep d X) {o : Offer} {zs : List Step}
    (h : ℕ) (c : E) (hz : ∀ z ∈ zs, z.test o = true) :
    (∑ x ∈ X, ∑ y ∈ X, majorant ‖x-y‖ zs * reach o.α o.β (h/100000) x y c)
      ≤ (totalCount h zs:ℝ)/base := by
  induction zs with
  | nil => simp [totalCount,majorant]
  | cons z zs ih =>
    have ha := Step.estimate hs (hz z List.mem_cons_self) h c
    have hb := ih (fun v hv => hz v (List.mem_cons_of_mem _ hv))
    simp only [majorant,add_mul,sum_add_distrib,totalCount,Nat.cast_add,add_div]
    exact add_le_add ha hb

/-- Coefficient in millionths, including division by two for unordered pairs. -/
def allowance (a : ℕ) := (a:ℝ)/1000000

theorem allowance_nn (a : ℕ) : 0 ≤ allowance a := by unfold allowance;positivity

def numberOK (zs : List Step) (h n a : ℕ) :=
  decide (totalCount h zs * 1000000 ≤ 2 * n * a * base)

theorem trace_bound {X : Finset E} (hs : Sep d X) {o : Offer} {zs : List Step}
    (hz : ∀ z ∈ zs, z.test o = true) (he : envelopes zs o.ramp.knots = true)
    {h n a : ℕ} (hh : numberOK zs h n a = true) (c : E) :
    traceMass X o c (h/100000) ≤ 2*n*allowance a := by
  have h0 : (totalCount h zs:ℝ) * 1000000 ≤ 2*n*(a:ℝ)*base := by
    exact_mod_cast of_decide_eq_true hh
  refine le_trans ?_ ((summed hs h c hz).trans ?_)
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (envelopes_sound he _) (reach_nn _ _ _ _ _ _)
  · rw [allowance,← mul_div_assoc,div_le_div_iff₀ base_pos (by norm_num)]
    exact h0

end LJ.Double
end
