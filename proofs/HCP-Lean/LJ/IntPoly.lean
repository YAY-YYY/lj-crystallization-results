/-!
Core integer arithmetic for an independently checkable polynomial certificate.
Coefficient lists start at degree zero. Trailing zeros are allowed.
-/
namespace LJ.IP

abbrev Poly := List Int

def plus : Poly → Poly → Poly
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

def times (c : Int) : Poly → Poly
  | [] => []
  | a::p => (c*a)::times c p

def lin (a b : Int) (p : Poly) : Poly := plus (times a p) (0 :: times b p)

def triple (p : Poly) : Poly := 0::0::0::p

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def atZero : Poly → Nat → Int
  | [], _ => 0
  | a::p, n => a*(fact (n+1):Int) + atZero p (n+1)

/-- Real numerator, imaginary numerator divided by r, and positive real denominator. -/
def lap : Poly → Nat → Poly × Poly × Poly
  | [], _ => ([],[],[1])
  | a::p, n =>
    let (A,B,D) := lap p (n+1)
    let C := plus (times (a*(fact n:Int)) D) A
    (plus C (0::times (-1) B), plus C B, lin 1 1 D)

def residual (p : Poly) (a b m : Int) : Poly :=
  let (_,B,D) := lap p 0
  plus (times a D) (triple (plus (times (-b) D)
    (triple (plus (times m D) (times (-1) B)))))

/-- Homogenized Möbius substitution (a+bt)/(c+dt), returning numerator and denominator. -/
def hom (a b c d : Int) : Poly → Poly × Poly
  | [] => ([],[1])
  | x::xs =>
    let (u,v) := hom a b c d xs
    let w := lin c d v
    (plus (times x w) (lin a b u),w)

def good : Poly → Bool
  | [] => true
  | x::p => decide (0 ≤ x) && good p

def band (p : Poly) (d a b : Nat) : Bool :=
  decide (a < b) && good (hom a b d d p).1

def lastRay (p : Poly) (d a : Nat) : Bool := good (hom a d d 0 p).1

def cover (p : Poly) (d : Nat) (r : Option Nat) : Nat → List Nat → Bool
  | a, [] => match r with
    | none => lastRay p d a
    | some b => band p d a b
  | a, b::xs => band p d a b && cover p d r b xs

end LJ.IP
