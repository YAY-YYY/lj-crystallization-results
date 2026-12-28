import LJ.Residual

/-! Finite configurations, stability and the diagonal convention. -/
noncomputable section
namespace LJ.Stability
open Finset
open scoped Classical

def V (r : ℝ) : ℝ := 1/r^12 - 2/r^6

/-- One ordered row with self interaction omitted. -/
def row (X : Finset E) (f : ℝ → ℝ) (x : E) : ℝ :=
  ∑ y ∈ X, if x = y then 0 else f ‖x-y‖

def pairs (X : Finset E) (f : ℝ → ℝ) := ∑ x ∈ X, row X f x

/-- Energy of unordered pairs, each counted once. -/
def energy (X : Finset E) : ℝ := pairs X V / 2

def levels : Set ℝ := {z | ∃ X : Finset E, X.Nonempty ∧ z = -energy X / X.card}
def B : ℝ := sSup levels

theorem levels_nonempty : levels.Nonempty := by
  let X : Finset E := {0}
  exact ⟨_, X, singleton_nonempty _, rfl⟩

theorem level_le {X : Finset E} (hX : X.Nonempty) {b : ℝ}
    (h : -(X.card:ℝ)*b ≤ energy X) : -energy X / X.card ≤ b := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hX))]
  linarith

theorem stability_le {b : ℝ} (h : ∀ X : Finset E, -(X.card:ℝ)*b ≤ energy X) :
    B ≤ b := by
  apply csSup_le levels_nonempty
  rintro _ ⟨X,hX,rfl⟩
  exact level_le hX (h X)

theorem pairs_erase {X : Finset E} (f : ℝ → ℝ) {x : E} (hx : x ∈ X) :
    pairs X f = pairs (X.erase x) f + 2*row X f x := by
  have h : ∀ y, row X f y = row (X.erase x) f y + (if x = y then 0 else f ‖x-y‖) := by
    intro y
    rw [row,row,← sum_erase_add X _ hx, norm_sub_rev y x]
    simp only [eq_comm (a := y) (b := x)]
  rw [pairs,← sum_erase_add X _ hx]
  conv_lhs => lhs; arg 2; ext y; rw [h y]
  rw [sum_add_distrib]
  have h' : row X f x = ∑ y ∈ X.erase x, if x = y then 0 else f ‖x-y‖ := by
    rw [row,← sum_erase_add X _ hx, if_pos rfl, add_zero]
  rw [h',pairs]
  ring

theorem diagonal {K : ℝ → ℝ} (h : NonnegSum K) (X : Finset E) :
    0 ≤ pairs X K + X.card*K 0 := by
  have hx (x : E) (hmem : x ∈ X) :
      ∑ y ∈ X, K ‖x-y‖ = row X K x + K 0 := by
    unfold row
    rw [← sum_erase_add X _ hmem,← sum_erase_add X (fun y => if x = y then 0 else K ‖x-y‖) hmem]
    simp only [sub_self,norm_zero,ite_true,add_zero]
    apply congrArg (· + K 0)
    apply sum_congr rfl
    intro y hy
    rw [if_neg (mem_erase.mp hy).1.symm]
  have g := h X id
  change 0 ≤ ∑ x ∈ X, ∑ y ∈ X, K ‖x-y‖ at g
  rw [sum_congr (s₂ := X) rfl hx,sum_add_distrib,sum_const,nsmul_eq_mul] at g
  exact g

/-- A residual bound on *all* finite sets implies a stability estimate. -/
theorem from_residual {K W : ℝ → ℝ} {R L s : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hK : NonnegSum K) (hW : ∀ r, 0 < r → K (s*r) - L * V r ≤ W (s*r))
    (hG : ∀ X : Finset E, pairs X W ≤ X.card * R) (X : Finset E) :
    -(X.card:ℝ)*((K 0 + R)/(2*L)) ≤ energy X := by
  let g : E ↪ E := ⟨fun x => s • x, smul_right_injective E hs.ne'⟩
  have h := hG (X.map g)
  have hd := diagonal hK (X.map g)
  rw [card_map] at h hd
  have hp : pairs (X.map g) K ≤ L * pairs X V + pairs (X.map g) W := by
    simp only [pairs,row,sum_map,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y _
    by_cases e : x = y
    · subst y; simp
    simp only [EmbeddingLike.apply_eq_iff_eq,e,if_false]
    change K ‖s • x - s • y‖ ≤ L * V ‖x-y‖ + W ‖s • x - s • y‖
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    linarith [hW _ (norm_sub_pos_iff.mpr e)]
  rw [energy, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end LJ.Stability
end
