import LJ.Rad

/-! A linear functional interprets the finite integer matrix certificate, including its tail credit. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open Finset
namespace Code

def value (v : Dev) (b : Matrix) : ℝ := dot (b.map (fun d => applyRow d v)) v
def score (m : Kind) (v : Dev) (z : Tot) :=
  value v z.matrix + 1296*((z.loss:ℝ)*v.u-48*(z.density:ℝ)*N m v)

theorem apply_add (v : Dev) (b d : Row) :
    applyRow (Ten.join Int.add b d) v = applyRow b v + applyRow d v := by
  have e (a b : ℤ) : Int.add a b = a+b := rfl
  simp only [applyRow,dot,Ten.map,Ten.join,e,Int.cast_add]
  ring

theorem apply_mul (v : Dev) (b : Row) (i : ℤ) :
    applyRow (b.map (fun j => i*j)) v = (i:ℝ)*applyRow b v := by
  simp only [applyRow,dot,Ten.map,Int.cast_mul]
  ring

theorem value_add (v : Dev) (b d : Matrix) :
    value v (Ten.join (Ten.join Int.add) b d) = value v b + value v d := by
  have e (b d : Matrix) : 
      (Ten.join (Ten.join Int.add) b d).map (fun x => applyRow x v) =
      Ten.join (· + ·) (b.map (fun x => applyRow x v)) (d.map (fun x => applyRow x v)) := by
    cases b; cases d
    simp only [Ten.map,Ten.join]
    congr 1 <;> exact apply_add _ _ _
  rw [value,e,value,value]
  simp only [dot,Ten.join]
  ring

theorem value_outer (v : Dev) (b : Row) (z : ℕ) :
    value v (outer z b) = z * applyRow b v^2 := by
  have e : (outer z b).map (fun x => applyRow x v) =
      b.map (fun i : ℤ => (((z:ℤ)*i:ℤ):ℝ)*applyRow b v) := by
    simp only [outer,Ten.map]
    congr 1 <;> exact apply_mul _ _ _
  rw [value,e,pow_two]
  conv_rhs => arg 2; arg 1; unfold applyRow
  simp only [dot,Ten.map,Int.cast_mul,Int.cast_natCast]
  ring

theorem value_zero (v : Dev) : value v zero.matrix = 0 := by
  simp [value,dot,zero,Ten.const,Ten.map,applyRow]

theorem score_zero (m : Kind) (v : Dev) : score m v zero = 0 := by
  rw [score,value_zero]
  simp [zero]

theorem score_add (m : Kind) (v : Dev) (b d : Tot) :
    score m v (plus b d) = score m v b + score m v d := by
  simp only [score,plus,value_add,Nat.cast_add]
  ring

theorem score_collect (m : Kind) (v : Dev) (n : ℕ) (f : ℕ → Tot) :
    score m v (collect n f) = ∑ i ∈ range n, score m v (f i) := by
  induction n with
  | zero => simpa only [range_zero,sum_empty] using score_zero m v
  | succ n ih =>
    rw [sum_range_succ,← ih,← score_add]
    rfl

def single (m : Kind) (s : Site) := stat m (bit s) s.2.1 s.2.2.1 s.2.2.2

theorem score_full (m : Kind) (v : Dev) :
    score m v (full m) = ∑ s ∈ cube 7, score m v (single m s) := by
  simp only [cube,sum_product,Fintype.sum_bool,← Exact.side_sum,single,bit]
  rw [full,score_add,add_comm]
  simp only [half,slab,score_collect,Bool.toNat_true,Bool.toNat_false]
  rfl

end Code

end LJ.Rigid
end
