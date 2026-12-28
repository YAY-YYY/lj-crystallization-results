import LJ.Mesh
import LJ.Star

/-! Evaluation of the node Gram matrices and of their Legendre expansion. -/
namespace LJ.Tri
open Finset Spin

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => isum f n + f n

theorem cast_isum (f : ℕ → ℤ) (n : ℕ) : (isum f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp only [isum, Int.cast_add, ih, sum_range_succ]

noncomputable def alt (k : ℕ) (p : ℝ) := if k%2=0 then (1:ℝ) else p

theorem alt_mul (k : ℕ) (p q : ℝ) : alt k (p*q) = alt k p * alt k q := by
  unfold alt; split <;> simp

abbrev Basis := ℕ → ℕ → ℤ
abbrev Factors := ℕ → ℕ → ℕ → ℤ

def deg (m : ℕ) := 2*m+1

def ModeOK (m k : ℕ) (f : ℕ → ℤ) : Prop := ∀ p t : ℝ,
  horner ((2*p*t)^2) (p^2)
    (fun j => (f (2*j):ℝ)+(f (2*j+1):ℝ)*(2*p*t)) m =
    (2:ℝ)^(2*deg m) * (p^2)^m * alt k p * leg k t

def BasisOK (m : ℕ) (V : Basis) : Prop := ∀ k, k ≤ deg m → ModeOK m k (V k)

structure Data where
  grid : Mesh
  v : Basis
  w : Factors
  width : ℕ

namespace Data
variable (A : Data)

def m := A.grid.n + 1
def L := deg A.m
def gram (k i j : ℕ) : ℤ :=
  isum (fun r => A.w k i r * A.w k j r) A.width
def gramBox (k i j : ℕ) := corners (A.gram k) i j
def transform (i j t : ℕ) : ℤ :=
  isum (fun k => A.gram k i j * A.v k t) (A.L+1)
def Matches : Prop := ∀ i j, i ≤ A.grid.size → j ≤ A.grid.size →
  ∀ t, t ≤ A.L → A.grid.coeff i j t = A.transform i j t

noncomputable def mix (k i r : ℕ) (s : ℝ) : ℝ :=
  (A.w k i r:ℝ)*(1-s)+(A.w k (i+1) r:ℝ)*s

theorem gram_eval (k i j : ℕ) (s t : ℝ) :
    (A.gramBox k i j).ev s t = ∑ r ∈ range A.width, A.mix k i r s * A.mix k j r t := by
  simp only [gramBox,corners,Quad.ev,gram,cast_isum,Int.cast_mul,
    sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold mix; ring

theorem tbl_eval (h : A.Matches) {i j : ℕ} (hi : i < A.grid.size) (hj : j < A.grid.size)
    (s r : ℝ) {t : ℕ} (ht : t ≤ A.L) :
    (A.grid.table i j t).ev s r =
      ∑ k ∈ range (A.L+1), (A.gramBox k i j).ev s r * (A.v k t:ℝ) := by
  simp only [Mesh.table,corners,Quad.ev,h _ _ hi.le hj.le t ht,h _ _ hi.le hj t ht,
    h _ _ hi hj.le t ht,h _ _ hi hj t ht,transform,cast_isum,Int.cast_mul,
    sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [gramBox, corners]; ring

theorem num_eval (h : A.Matches) (hv : BasisOK A.m A.v)
    {i j : ℕ} (hi : i < A.grid.size) (hj : j < A.grid.size) (s r p t : ℝ) :
    num A.m (A.grid.table i j) s r (2*p*t) (p^2) =
    (2:ℝ)^(2*A.L) * (p^2)^A.m *
    ∑ k ∈ range (A.L+1), (A.gramBox k i j).ev s r * alt k p * leg k t := by
  let G (k : ℕ) := (A.gramBox k i j).ev s r
  let term (k q : ℕ) := (A.v k (2*q) : ℝ) + (A.v k (2*q+1) : ℝ) * (2*p*t)
  calc
    _ = ∑ q ∈ range (A.m+1), ∑ k ∈ range (A.L+1),
        G k * (term k q * ((2*p*t)^2)^q * (p^2)^(A.m-q)) := by
      rw [num,horner_sum]
      refine sum_congr rfl fun q hq => ?_
      have hq' := mem_range.mp hq
      have h0 : 2*q ≤ A.L := by unfold L deg; omega
      have h1 : 2*q+1 ≤ A.L := by unfold L deg; omega
      rw [A.tbl_eval h hi hj s r h0, A.tbl_eval h hi hj s r h1]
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

end Data
end LJ.Tri
