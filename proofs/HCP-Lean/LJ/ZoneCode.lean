import LJ.BondCode

/-!
Enclosure of squared height and squared area. Generalized Schur complement
with arbitrary trial projection u/G,v/G. No projection hint is trusted.
-/
namespace LJ.Screen

def d4 (l r : Nat6) : Int := 4*(l.x:Int)*l.y-(r.d:Int)^2

def Box.dl (B : Box) := (d4 B.l B.r / (4*(G:Int))).toNat
def Box.dr (B : Box) := (-(-d4 B.r B.l / (4*(G:Int)))).toNat

def loss (x y d s t : Int) : Int := y*s^2+x*t^2-d*s*t

def corner (B : Box) : Int :=
  let s := (B.r.x:Int)+B.l.j-B.l.m
  let t := (B.r.y:Int)+B.l.j-B.l.n
  (B.l.j:Int) + (-loss B.r.x B.r.y B.l.d s t) / d4 B.r B.l

def Box.hl (B : Box) := max 145924 (corner B).toNat

def trial (u v : Int) : Lin :=
  let g : Int := G
  ⟨0,⟨u*(u-g),v*(v-g),g*(g-u-v),g*u,g*v,u*v⟩⟩

def Box.hr (B : Box) (p : Plan) :=
  min G (min B.r.j (min B.r.m (min B.r.n
    (-(-(trial p.u p.v).top B / (G:Int)^2)).toNat)))

def errX (u v : Int) : Lin := ⟨0,⟨(G:Int)-2*u,0,G,-(G:Int),0,-v⟩⟩
def errY (u v : Int) : Lin := ⟨0,⟨0,(G:Int)-2*v,G,0,-(G:Int),-u⟩⟩

def correction (B : Box) (u v : Int) : Int :=
  let s := (errX u v).size B
  let t := (errY u v).size B
  (-loss B.r.x B.r.y (-(B.r.d:Int)) s t) / d4 B.l B.r

def hPlane (B : Box) (p : Plan) : Lin :=
  (trial p.u p.v).shift (correction B p.u p.v)

/-- Squared area support in units 1/(16 G²). -/
def dPlane (B : Box) : Lin :=
  let x := (B.l.x:Int)+B.r.x
  let y := (B.l.y:Int)+B.r.y
  let d := (B.l.d:Int)+B.r.d
  ⟨-4*x*y+d^2-4*((B.r.x:Int)-B.l.x)*((B.r.y:Int)-B.l.y)-((B.r.d:Int)-B.l.d)^2,
    ⟨8*y,8*x,0,0,0,-4*d⟩⟩

def farLine (B : Box) (p : Plan) (t k : Nat) : Lin :=
  (((hPlane B p).times (16*(t:Int))).plus ((dPlane B).times ((G:Int)*k))).shift
    (-16*(G:Int)^2*((p.b:Int)*G+(t:Int)*p.hc+(k:Int)*p.dc))

def gap4 (B : Box) : Int := 4*(B.l.x:Int)^2-(B.r.d:Int)^2

def omitted (B : Box) : Int :=
  -409*(H:Int)*(4*(B.l.x:Int)*G)^3 / (100000*(gap4 B)^3)

end LJ.Screen
