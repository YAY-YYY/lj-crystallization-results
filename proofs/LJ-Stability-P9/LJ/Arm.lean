import LJ.Locate

/-! A star is supported only on the active arm intervals. Odd levels use
one extra factor of the radius in thousandths. No approximate square root
of a matrix enters the arguments; the factors themselves are integers. -/
noncomputable section
namespace LJ.Tri.Data
open Finset Spin Stability
open scoped Classical

variable (A : Data)
def refIndex := A.grid.size+1

def star : Star where
  deg := A.L
  width := A.width
  ref := fun j => (A.w 0 A.refIndex j:ℝ)
  arm := fun k j a =>
    if A.grid.Active a then
      A.mix k (A.grid.seek a) j (A.grid.param a) * alt k (radius a)
    else 0

variable {A} {a b c : ℝ}
theorem dot_zero (ha : ¬A.grid.Active a) (k : ℕ) (b : ℝ) :
    A.star.dot k a b = 0 := by
  simp [Star.dot,star,ha]

theorem cost_zero (ha : ¬A.grid.Active a) (b c : ℝ) :
    A.star.C a b c = 0 := by
  simp [Star.C, dot_zero ha]

theorem fee_zero (ha : ¬A.grid.Active a) : A.star.fee a = 0 := by
  simp [Star.fee,Star.diag,Star.crossTerm,Star.dot,star,ha]

theorem dot_eval (ha : A.grid.Active a) (hb : A.grid.Active b) (k : ℕ) :
    A.star.dot k a b =
      (A.gramBox k (A.grid.seek a) (A.grid.seek b)).ev (A.grid.param a) (A.grid.param b)
      * alt k (radius a * radius b) := by
  rw [A.gram_eval,alt_mul,sum_mul]
  simp only [Star.dot,star,if_pos ha,if_pos hb]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem num_cost (h : A.Matches) (hv : BasisOK A.m A.v)
    (ha : A.grid.Active a) (hb : A.grid.Active b) (ha' : 0 < a) (hb' : 0 < b) (c : ℝ) :
    num A.m (A.grid.table (A.grid.seek a) (A.grid.seek b)) (A.grid.param a) (A.grid.param b)
      (radius a ^ 2 + radius b ^ 2 - radius c ^ 2) (radius a ^ 2 * radius b ^ 2) =
      (2:ℝ)^(2*A.L) * (radius a ^ 2 * radius b ^ 2)^A.m * A.star.C a b c := by
  have hh := A.num_eval h hv ha.lt_size hb.lt_size (A.grid.param a) (A.grid.param b)
    (radius a * radius b) (angle a b c)
  have hT : 2 * (radius a * radius b) * angle a b c =
      radius a ^ 2 + radius b ^ 2 - radius c ^ 2 := by
    unfold radius angle
    field_simp
    ring
  rw [hT,mul_pow] at hh
  rw [hh,Star.C]
  apply congrArg
  exact sum_congr rfl fun k _ => congrArg (· * leg k (angle a b c)) (dot_eval ha hb k).symm

theorem scaled_corner (h : A.Matches) (hv : BasisOK A.m A.v)
    (ha : A.grid.Active a) (hb : A.grid.Active b) (ha' : 0 < a) (hb' : 0 < b) (c : ℝ) :
    LJ.Tri.corner A.grid.n (A.grid.table (A.grid.seek a) (A.grid.seek b))
      (radius a ^ 2) (radius b ^ 2) (radius c ^ 2) (A.grid.param a) (A.grid.param b) =
      (2:ℝ)^(2*A.L) * (radius a ^ 2 * radius b ^ 2 * radius c ^ 2)^A.m *
      A.star.C a b c := by
  unfold LJ.Tri.corner
  change num A.m _ _ _ _ _ * _ ^ A.m = _
  rw [num_cost h hv ha hb ha' hb',mul_pow (_ * _) (radius c ^ 2)]
  ring

end LJ.Tri.Data
end
