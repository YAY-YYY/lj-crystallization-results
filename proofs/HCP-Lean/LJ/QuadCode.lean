/-!
Core integer operations for finite quadratic moment sums.
A row is 36 times the vector of coefficients of the squared length increment.
Integer moment weights are rounded up. The scalar inverse-cube mass is rounded down.
-/
namespace LJ.Rigid

inductive Kind where
  | aba | abc | sq
  deriving DecidableEq

structure Ten (α : Type) where
  t : α
  l : α
  f : α
  g : α
  a : α
  b : α
  p : α
  q : α
  r : α
  u : α
  deriving DecidableEq

def Ten.map {α β : Type} (f : α → β) (x : Ten α) : Ten β :=
  ⟨f x.t, f x.l, f x.f, f x.g, f x.a, f x.b, f x.p, f x.q, f x.r, f x.u⟩

def Ten.join {α β γ : Type} (f : α → β → γ) (x : Ten α) (y : Ten β) : Ten γ :=
  ⟨f x.t y.t, f x.l y.l, f x.f y.f, f x.g y.g, f x.a y.a, f x.b y.b, f x.p y.p, f x.q y.q, f x.r y.r, f x.u y.u⟩

def Ten.const {α : Type} (a : α) : Ten α := ⟨a,a,a,a,a,a,a,a,a,a⟩

namespace Code
abbrev Row := Ten Int
abbrev Matrix := Ten Row

structure Tot where
  density : Nat
  loss : Nat
  matrix : Matrix
  deriving DecidableEq

def G : Nat := 10^14
def A : Nat := 1296*G
def plus (x y : Tot) : Tot :=
  ⟨x.density+y.density,x.loss+y.loss,
    Ten.join (Ten.join Int.add) x.matrix y.matrix⟩

def zero : Tot := ⟨0,0,Ten.const (Ten.const 0)⟩
def outer (c : Nat) (x : Row) : Matrix :=
  x.map (fun i => x.map fun j => (c:Int)*i*j)

def n (e k : Int) := 2*k+e
def phase (m : Kind) (e k : Int) := if m = .abc then n e k else e
def x (m : Kind) (e i j k : Int) :=
  if m = .sq then 6*i+3*e else 6*i+3*j+3*phase m e k
def y (m : Kind) (e j k : Int) :=
  if m = .sq then 6*j+3*e else 3*j+phase m e k
def κ (m : Kind) : Int := if m = .sq then 1 else 3
def rho (m : Kind) (e i j k : Int) := (x m e i j k)^2+κ m*(y m e j k)^2
def cn (m : Kind) (e k : Int) := (if m = .sq then 18 else 12)*(n e k)^2
def rad (m : Kind) (e i j k : Int) :=
  (rho m e i j k+36*(n e k)^2-cn m e k).toNat

def row (m : Kind) (e i j k : Int) : Row :=
  let X := x m e i j k
  let Y := y m e j k
  let N := n e k
  let d := κ m
  ⟨rho m e i j k-cn m e k,36*N^2,X^2-d*Y^2,2*d*X*Y,12*X*N,
    12*d*Y*N,12*X*e,12*d*Y*e,72*e*N,36*e-36*N^2⟩

def factor (z : Nat) := G*(22*z^3-50*36^3)*36^5 / z^8 + 1
def lift (z : Nat) (e k : Int) := G*36^4*8*((n e k)^2-e).toNat/z^4 + 1
def mass (z : Nat) := G*36^3/z^3

def stat (m : Kind) (e i j k : Int) : Tot :=
  let z := rad m e i j k
  if z = 0 ∨ 1296 < z then zero
  else if z < 72 then ⟨mass z,0,zero.matrix⟩
  else ⟨mass z,lift z e k,outer (factor z) (row m e i j k)⟩

def collect (size : Nat) (f : Nat → Tot) :=
  Nat.rec (motive := fun _ => Tot) zero (fun i x => plus x (f i)) size

def slab (m : Kind) (e i : Nat) :=
  collect 15 fun j => collect 15 fun k =>
    stat m e ((i:Int)-7) ((j:Int)-7) ((k:Int)-7)
def half (m : Kind) (e : Nat) := collect 15 (slab m e)
def full (m : Kind) := plus (half m 0) (half m 1)

theorem more {f : Nat → Tot} {n : Nat} {x y : Tot}
    (h : collect n f = x) (g : f n = y) : collect (n+1) f = plus x y := by
  rw [← h,← g]
  rfl

end Code
end LJ.Rigid
