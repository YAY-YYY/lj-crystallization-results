import LJ.Finite

/-! Collect the three actual rooted angles, before estimating any one of them. -/
noncomputable section
namespace LJ.Stability
open Finset
open scoped Classical

def Sep (d : ℝ) (X : Finset E) :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → d ≤ ‖x-y‖

abbrev Cost := ℝ → ℝ → ℝ → ℝ

def corner (C : Cost) (x y z : E) : ℝ :=
  if x = y ∨ y = z ∨ z = x then 0 else C ‖x-y‖ ‖x-z‖ ‖y-z‖

def cone (C : Cost) (X : Finset E) (x : E) :=
  ∑ y ∈ X, ∑ z ∈ X, corner C x y z

def Cyclic (C : Cost) (d : ℝ) : Prop :=
  ∀ a b c : ℝ, d ≤ a → d ≤ b → d ≤ c →
    a ≤ b+c → b ≤ a+c → c ≤ a+b →
    C a b c + C c a b + C b c a ≤ 0

theorem cycle_sum (X : Finset E) (f : E → E → E → ℝ) :
    ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f y z x = ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cone_nonpos {X : Finset E} {d : ℝ} (hX : Sep d X) {C : Cost}
    (h : Cyclic C d) : ∑ x ∈ X, cone C X x ≤ 0 := by
  have h0 : ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X,
      (corner C x y z + corner C y z x + corner C z x y) ≤ 0 := by
    refine sum_nonpos fun x hx => sum_nonpos fun y hy => sum_nonpos fun z hz => ?_
    by_cases e : x = y ∨ y = z ∨ z = x
    · rcases e with e|e|e <;> subst_vars <;> simp [corner]
    push_neg at e
    obtain ⟨hxy,hyz,hzx⟩ := e
    simp only [corner,hxy,hyz,hzx,or_self,if_false]
    rw [norm_sub_rev y x,norm_sub_rev z x,norm_sub_rev z y]
    apply h _ _ _ (hX x hx y hy hxy) (hX x hx z hz hzx.symm) (hX y hy z hz hyz)
    · rw [norm_sub_rev y z]; exact norm_sub_le_norm_sub_add_norm_sub x z y
    · exact norm_sub_le_norm_sub_add_norm_sub x y z
    · rw [norm_sub_rev x y]; exact norm_sub_le_norm_sub_add_norm_sub y x z
  have g := cycle_sum X (fun x y z => corner C y z x)
  simp only [sum_add_distrib] at h0
  rw [g,cycle_sum X (corner C)] at h0
  unfold cone
  linarith

theorem separated_bound {X : Finset E} {d R : ℝ} {W : ℝ → ℝ} {C : Cost}
    (hX : Sep d X) (hc : Cyclic C d)
    (h : ∀ x ∈ X, row X W x ≤ R + cone C X x) :
    pairs X W ≤ X.card*R := by
  have he := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  exact he.trans (add_le_of_nonpos_right (cone_nonpos hX hc))

end LJ.Stability
end
