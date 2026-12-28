import LJ.Exact

/-!
Integer-only arithmetic used for the numerical corollary.
The power routine brackets exp(-U/576) or exp(-B V/16) by interval
multiplication. When the fuel runs out the interval [0,1] is safe.
-/
namespace LJ.Ewald.Code

def P : Nat := 666479002488
def D : Nat := 10^12
def C : Nat := 36*D
def Z : Nat := 10^25
def G : Nat := 10^21
def hu : Nat := 9982653950580322003264564
def hv : Nat := 9592007075189695324754700

def product (hi : Bool) (a b : Nat) := a*b/Z + hi.toNat

def power (hi : Bool) (x fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun n => if n = 0 then Z else if hi then Z else 0)
    (fun _ prev n =>
      if n = 0 then Z
      else
        let t := prev (n/2)
        let a := product hi t t
        if n%2 = 0 then a else product hi (x+hi.toNat) a)
    fuel

def radius (U V : Nat) := D*U+36*P*V

def numerator (k A : Nat) :=
  6*(16*C)^3+6*A*(16*C)^2+3*A^2*(16*C)+k*A^3

def den := 6*(16*C)^3

def piece (j k : Nat) (hi : Bool) (U V : Nat) :=
  let A := radius U V
  let base := G*C^(j+k)*V^k
  if j = 3 then
    (base * numerator k A * power hi hu 18 U * power hi hv 14 V) /
      (A^(j+k) * den * Z^2)
  else base / A^(j+k)

def line (N j k : Nat) (hi : Bool) (e x y : Nat) :=
  Exact.total (2*N+1) fun z =>
    piece j k hi (Exact.u N e x y) (Exact.v N e z)
def slab (N j k : Nat) (hi : Bool) (e x : Nat) :=
  Exact.total (2*N+1) (line N j k hi e x)
def part (N j k : Nat) (hi : Bool) (e : Nat) :=
  Exact.total (2*N+1) (slab N j k hi e)
def total (N j k : Nat) (hi : Bool) :=
  part N j k hi 0 + part N j k hi 1

end LJ.Ewald.Code
