/-!
Integer computations for HCP. This file only needs Lean core.
A multiple of 36 removes all denominators from the planar metric.
-/
namespace LJ.Exact

def total (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i x => x + f i) n

def square (a b : Nat) := (a-b)^2 + (b-a)^2

def u (N e x y : Nat) :=
  square (6*x + 3*y + 3*e) (9*N) + 3*square (3*y+e) (3*N)

def v (N e z : Nat) := square (2*z+e) (2*N)

def grid : Nat := 10^14

def val (D P j k U V : Nat) :=
  grid * (36*D)^(j+k) * V^k / (D*U + 36*P*V)^(j+k)

def line (N D P j k e x y : Nat) := total (2*N+1) fun z =>
  val D P j k (u N e x y) (v N e z)

def slab (N D P j k e x : Nat) := total (2*N+1) (line N D P j k e x)

def part (N D P j k e : Nat) := total (2*N+1) (slab N D P j k e)

def units (N D P j k : Nat) := part N D P j k 0 + part N D P j k 1

end LJ.Exact
