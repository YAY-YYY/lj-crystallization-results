import LJ.Match
import LJ.Q.Interior

/-! Matrix factors include the curvature vectors as additional rows.
Only a dot product of integer vectors is used, including for these rows. -/
namespace LJ.Tri.Data
open Finset Spin

variable (A : Data)

def qBox (k i j : ℕ) := Q.patch (A.gram k) (A.grid.size+1) i j
def qRef := 2*A.grid.size+1

def QMatches : Prop := ∀ i j, i ≤ 2*A.grid.size → j ≤ 2*A.grid.size →
  ∀ t, t ≤ A.L → A.grid.coeff i j t = A.transform i j t

def qRow (i : ℕ) := each (2*A.grid.size) (A.colEq i)

theorem qMatches_of_rows (h : ∀ i, i ≤ 2*A.grid.size → A.qRow i = true) :
    A.QMatches := by
  intro i j hi hj t ht
  exact beq_iff_eq.mp (each_spec.mp (each_spec.mp (h i hi) j hj) t ht)

noncomputable def qMix (k i r : ℕ) (s : ℝ) : ℝ :=
  A.mix k i r s + A.w k (A.grid.size+1+i) r * (s*(1-s))

theorem qGram_eval (k i j : ℕ) (s t : ℝ) :
    (A.qBox k i j).ev s t = ∑ r ∈ range A.width, A.qMix k i r s * A.qMix k j r t := by
  simp only [qBox,Q.patch,corners,Q.Patch.ev,Quad.ev,gram,cast_isum,Int.cast_mul,
    sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold qMix mix; ring

theorem qTbl_eval (h : A.QMatches) {i j : ℕ} (hi : i < A.grid.size) (hj : j < A.grid.size)
    (s r : ℝ) {t : ℕ} (ht : t ≤ A.L) :
    (Q.table A.grid i j t).ev s r =
      ∑ k ∈ range (A.L+1), (A.qBox k i j).ev s r * (A.v k t:ℝ) := by
  have i0 : i ≤ 2*A.grid.size := by omega
  have i1 : i+1 ≤ 2*A.grid.size := by omega
  have i2 : A.grid.size+1+i ≤ 2*A.grid.size := by omega
  have j0 : j ≤ 2*A.grid.size := by omega
  have j1 : j+1 ≤ 2*A.grid.size := by omega
  have j2 : A.grid.size+1+j ≤ 2*A.grid.size := by omega
  simp only [Q.table,Q.patch,corners,Q.Patch.ev,Quad.ev,
    h _ _ i0 j0 t ht,h _ _ i0 j1 t ht,h _ _ i0 j2 t ht,
    h _ _ i1 j0 t ht,h _ _ i1 j1 t ht,h _ _ i1 j2 t ht,
    h _ _ i2 j0 t ht,h _ _ i2 j1 t ht,h _ _ i2 j2 t ht,
    transform,cast_isum,Int.cast_mul,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [qBox,Q.patch,corners]; ring

theorem qNum_eval (h : A.QMatches) (hv : BasisOK A.m A.v)
    {i j : ℕ} (hi : i < A.grid.size) (hj : j < A.grid.size) (s r p t : ℝ) :
    Q.numerator A.m (Q.table A.grid i j) s r (2*p*t) (p^2) =
    (2:ℝ)^(2*A.L) * (p^2)^A.m *
    ∑ k ∈ range (A.L+1), (A.qBox k i j).ev s r * alt k p * leg k t := by
  let G (k : ℕ) := (A.qBox k i j).ev s r
  let term (k q : ℕ) := (A.v k (2*q) : ℝ) + (A.v k (2*q+1) : ℝ) * (2*p*t)
  calc
    _ = ∑ q ∈ range (A.m+1), ∑ k ∈ range (A.L+1),
        G k * (term k q * ((2*p*t)^2)^q * (p^2)^(A.m-q)) := by
      rw [Q.numerator,horner_sum]
      refine sum_congr rfl fun q hq => ?_
      have hq' := mem_range.mp hq
      have h0 : 2*q ≤ A.L := by unfold L deg; omega
      have h1 : 2*q+1 ≤ A.L := by unfold L deg; omega
      rw [A.qTbl_eval h hi hj s r h0, A.qTbl_eval h hi hj s r h1]
      simp only [sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      unfold G term; ring
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [← mul_sum,← horner_sum]
      have he := hv k (Nat.le_of_lt_succ (mem_range.mp hk)) p t
      unfold term G
      rw [he]
      unfold L; ring

end LJ.Tri.Data
