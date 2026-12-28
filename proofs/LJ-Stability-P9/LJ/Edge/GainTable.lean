import LJ.Edge.GainRow

/-! A reusable certificate for combining rows, including the column checks. -/
noncomputable section
namespace LJ.Edge.Gain

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

def Acol (rs : List Row) (k : ℕ) := (rs.map (fun r => r.A k)).sum

def Bcol (rs : List Row) (k : ℕ) := (rs.map (fun r => r.B k)).sum

def total (rs : List Row) (X : Finset E) (v : E) :=
  (rs.map (fun r => r.pay X v)).sum

def checkTable (rs : List Row) (n m N B : ℕ) : Bool :=
  0 < n && 0 < N && rs.all (fun r => r.valid n m) &&
    (List.range 5).all fun k => Acol rs k ≤ N && (B:ℤ) ≤ Bcol rs k

structure Certified (rs : List Row) (n m N B : ℕ) : Prop where
  chord : 0 < n
  den : 0 < N
  rows : ∀ r ∈ rs, r.valid n m = true
  cols : ∀ k < 5, Acol rs k ≤ N ∧ (B:ℤ) ≤ Bcol rs k

variable {rs : List Row} {X : Finset E} {n m N B : ℕ}

theorem checkTable_sound (he : checkTable rs n m N B = true) : Certified rs n m N B := by
  simp only [checkTable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at he
  exact ⟨he.1.1.1,he.1.1.2,he.1.2,he.2⟩

theorem total_cons (r : Row) (rs : List Row) (X : Finset E) (v : E) :
    total (r::rs) X v = r.pay X v + total rs X v := by
  simp only [total,List.map_cons,List.sum_cons]

theorem total_eq (rs : List Row) (X : Finset E) (v : E) :
    total rs X v = Acol rs (active X v).card * deficit X v - Bcol rs (active X v).card := by
  induction rs with
  | nil => simp [total,Acol,Bcol]
  | cons r rs ih =>
    rw [total_cons,ih]
    simp only [Row.pay,Acol,Bcol,List.map_cons,List.sum_cons,Nat.cast_add,Int.cast_add]
    ring

theorem Certified.bound (he : Certified rs n m N B) (hs : Sep d X) (v : E) :
    total rs X v ≤ N * deficit X v - B := by
  rw [total_eq]
  obtain ⟨ha,hb⟩ := he.cols _ (Nat.lt_succ_of_le (active_card hs v))
  exact sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (deficit_nn hs v))
    (by exact_mod_cast hb)

end LJ.Edge.Gain
end
