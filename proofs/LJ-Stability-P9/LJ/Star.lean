import LJ.Cyclic
import LJ.Zonal

/-! Local Gram forms with one fixed reference in the constant mode. -/
noncomputable section
namespace LJ.Stability
open Finset Angular Spin
open scoped RealInnerProductSpace Classical

def direction (x y : E) : Dir :=
  if h : x = y then ⟨axis 0,by simp [axis]⟩
  else ⟨‖x-y‖⁻¹ • (x-y),by
    have hp := (norm_sub_pos_iff.mpr h).ne'
    simp [norm_smul,hp]⟩

def angle (a b c : ℝ) := (a^2+b^2-c^2)/(2*a*b)

theorem direction_dot {x y z : E} (hy : x ≠ y) (hz : x ≠ z) :
    ⟪(direction x y).val,(direction x z).val⟫ = angle ‖x-y‖ ‖x-z‖ ‖y-z‖ := by
  have ha := norm_sub_pos_iff.mpr hy
  have hb := norm_sub_pos_iff.mpr hz
  have h := norm_sub_sq_real (x-y) (x-z)
  rw [show x-y-(x-z) = z-y by abel,norm_sub_rev z y] at h
  simp only [direction,dif_neg hy,dif_neg hz,real_inner_smul_left,real_inner_smul_right,angle]
  rw [h]
  field_simp
  ring

structure Star where
  deg : ℕ
  width : ℕ
  ref : ℕ → ℝ
  arm : ℕ → ℕ → ℝ → ℝ

namespace Star
variable (A : Star)

def dot (k : ℕ) (a b : ℝ) :=
  ∑ j ∈ range A.width, A.arm k j a * A.arm k j b
def crossTerm (a : ℝ) := ∑ j ∈ range A.width, A.ref j * A.arm 0 j a
def price := ∑ j ∈ range A.width, A.ref j ^ 2
def diag (a : ℝ) := ∑ k ∈ range (A.deg+1), A.dot k a a
def C : Cost := fun a b c =>
  ∑ k ∈ range (A.deg+1), A.dot k a b * leg k (angle a b c)
def fee (a : ℝ) := A.diag a + 2*A.crossTerm a

theorem csymm (a b c : ℝ) : A.C a b c = A.C b a c := by
  have h : angle a b c = angle b a c := by unfold angle; ring
  unfold C dot
  rw [h]
  exact sum_congr rfl fun _ _ => congrArg (· * _) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem cd (a : ℝ) (ha : 0 < a) : A.C a a 0 = A.diag a := by
  have e : angle a a 0 = 1 := by unfold angle; field_simp; ring
  simp [C,diag,e]

theorem harmonic (x : E) (T : Finset E) (ht : x ∉ T) (k : ℕ) :
    0 ≤ ∑ y ∈ T, ∑ z ∈ T,
      A.dot k ‖x-y‖ ‖x-z‖ * leg k (angle ‖x-y‖ ‖x-z‖ ‖y-z‖) := by
  simp only [dot,sum_mul]
  rw [show (∑ y ∈ T, ∑ z ∈ T, ∑ j ∈ range A.width,
        A.arm k j ‖x-y‖ * A.arm k j ‖x-z‖ * leg k (angle ‖x-y‖ ‖x-z‖ ‖y-z‖)) =
      ∑ j ∈ range A.width, ∑ y ∈ T, ∑ z ∈ T,
        A.arm k j ‖x-y‖ * A.arm k j ‖x-z‖ * leg k (angle ‖x-y‖ ‖x-z‖ ‖y-z‖) by
        rw [sum_comm (s := range A.width)];exact sum_congr rfl fun _ _ => sum_comm]
  refine sum_nonneg fun j _ => ?_
  refine (zonal T (direction x) (fun y => A.arm k j ‖x-y‖) k).trans_eq ?_
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  rw [direction_dot (x := x) (y := y) (z := z) (fun e => ht (e.symm ▸ hy)) (fun e => ht (e.symm ▸ hz))]

theorem square (x : E) (T : Finset E) :
    0 ≤ A.price + 2 * ∑ y ∈ T, A.crossTerm ‖x-y‖ +
      ∑ y ∈ T, ∑ z ∈ T, A.dot 0 ‖x-y‖ ‖x-z‖ := by
  have hh (j : ℕ) : 0 ≤ A.ref j ^ 2 + 2 * (∑ y ∈ T, A.ref j * A.arm 0 j ‖x-y‖) +
      ∑ y ∈ T, ∑ z ∈ T, A.arm 0 j ‖x-y‖ * A.arm 0 j ‖x-z‖ := by
    simp only [← mul_sum,← sum_mul]
    nlinarith [sq_nonneg (A.ref j + ∑ y ∈ T, A.arm 0 j ‖x-y‖)]
  have h := sum_nonneg (s := range A.width) fun j _ => hh j
  simp only [sum_add_distrib, ← mul_sum] at h
  unfold price crossTerm dot
  conv_rhs => lhs; rhs; rhs; rw [sum_comm]
  conv_rhs => rhs; arg 2; ext y; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← mul_sum]
  exact h

theorem total (x : E) (T : Finset E) (ht : x ∉ T) :
    0 ≤ A.price + 2 * ∑ y ∈ T, A.crossTerm ‖x-y‖ +
      ∑ y ∈ T, ∑ z ∈ T, A.C ‖x-y‖ ‖x-z‖ ‖y-z‖ := by
  unfold C
  conv_rhs => rhs; arg 2; ext y; rw [sum_comm]
  rw [sum_comm (s := T) (t := range (A.deg+1)),sum_range_succ',add_comm (∑ k ∈ range A.deg, _),
    ← add_assoc]
  simp only [leg_zero,mul_one]
  exact add_nonneg (A.square x T) (sum_nonneg fun k _ => A.harmonic x T ht (k+1))

theorem local_bound (X : Finset E) {x : E} (hx : x ∈ X) {W : ℝ → ℝ}
    (hw : ∀ y ∈ X, x ≠ y → W ‖x-y‖ + A.fee ‖x-y‖ ≤ 0) :
    row X W x ≤ A.price + cone A.C X x := by
  let T := X.erase x
  have hx' : x ∉ T := by simp [T]
  have hn {y} (hy : y ∈ T) : x ≠ y := (mem_erase.mp hy).1.symm
  have he : row X W x = ∑ y ∈ T, W ‖x-y‖ := by
    rw [row,← sum_erase_add X _ hx,if_pos rfl,add_zero]
    exact sum_congr rfl fun y hy => if_neg (hn hy)
  have hj : cone A.C X x = ∑ y ∈ T, ∑ z ∈ T, corner A.C x y z := by
    rw [cone,← sum_erase_add X _ hx]
    simp only [corner,true_or,ite_true,sum_const_zero,add_zero]
    apply sum_congr rfl
    intro y _
    rw [← sum_erase_add X _ hx]
    simp [T]
  have eq (y) (hy : y ∈ T) : ∑ z ∈ T, A.C ‖x-y‖ ‖x-z‖ ‖y-z‖ =
      A.diag ‖x-y‖ + ∑ z ∈ T, corner A.C x y z := by
    rw [← sum_erase_add T _ hy,← sum_erase_add T (fun z => corner A.C x y z) hy,
        sub_self,norm_zero,A.cd _ (norm_sub_pos_iff.mpr (hn hy)),add_comm]
    simp only [corner, or_true,true_or,ite_true,add_zero]
    apply congrArg (A.diag ‖x-y‖ + ·)
    refine sum_congr rfl fun z hz => ?_
    rw [if_neg (not_or.mpr ⟨hn hy,not_or.mpr ⟨(mem_erase.mp hz).1.symm,(hn (mem_erase.mp hz).2).symm⟩⟩)]
  have h := A.total x T hx'
  rw [sum_congr (s₂ := T) rfl eq,sum_add_distrib] at h
  have h' := sum_nonpos (s := T) fun y hy => hw y (mem_erase.mp hy).2 (hn hy)
  simp only [fee,sum_add_distrib,← mul_sum] at h'
  rw [he,hj]
  linarith

end Star
end LJ.Stability
end
