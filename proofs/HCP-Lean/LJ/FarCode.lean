import LJ.ZoneCode

/-! Nine checks suffice for the four pieces of an upper bound. -/
namespace LJ.Screen

def expRaw (T h : Nat) :=
  S*(1280*G - T*h)^256 / (1280*G)^256

def heatR (h : Nat) : Int :=
  let g : Int := G
  let z : Int := h
  let n := 82324*1021*16000*g*S -
    1000000000*(80*(5*g+88*z)*expRaw 88 h + 621*(g+20*z)*expRaw 100 h)
  let d := 16000*1000000000*g*S
  Int.neg ((-(S:Int)*g^2*n)/(d*z^2))

def heatF (m h : Nat) : Int :=
  let g : Int := G
  let z : Int := h
  let w : Int := m
  let n := 82324*16384*10000^2*z^6 - 384*1000000*w*10000*z^3*g^3 +
    315*1000000*w^2*g^6
  let d : Int := 1000000*16384*10000^2
  Int.neg ((-(S:Int)*g^2*n)/(d*z^8))

def capHeat (m h : Nat) : Int := if m = 0 then heatR h else heatF m h

def major (p : Plan) (t k h d : Nat) : Int :=
  (p.b:Int)*G + (t:Int)*((p.hc:Int)-h) + (k:Int)*((p.dc:Int)-d)

def cornerOK (m : Nat) (p : Plan) (t k h d : Nat) : Bool :=
  decide (0 ≤ major p t k h d) &&
  decide ((3141593*capHeat m h)^2*G ≤ (major p t k h d)^2*d)

def rowOK (m : Nat) (B : Box) (p : Plan) (t h : Nat) : Bool :=
  cornerOK m p t p.k h B.dl && cornerOK m p t p.k h p.dc &&
  cornerOK m p t p.k' h B.dr

def majorOK (m : Nat) (B : Box) (p : Plan) : Bool :=
  decide (0 < d4 B.l B.r) && decide (0 < gap4 B) &&
  decide (0 < B.dl) && decide (B.dl ≤ p.dc) && decide (p.dc ≤ B.dr) &&
  decide (B.hl ≤ p.hc) && decide (p.hc ≤ B.hr p) &&
  rowOK m B p p.t B.hl && rowOK m B p p.t p.hc && rowOK m B p p.t' (B.hr p)

def mainLine (B : Box) (p : Plan) :=
  (((panel B rows).line.plus (diagonal B p)).shift (omitted B))

def faceOK (B : Box) (p : Plan) (t k i : Nat) : Bool :=
  decide (p.goal ≤ finish B p i ((mainLine B p).plus (farLine B p t k)))

def leaf (m : Nat) (B : Box) (p : Plan) : Bool :=
  decide (B.hr p < B.hl) ||
  (majorOK m B p && faceOK B p p.t p.k 0 && faceOK B p p.t p.k' 5 &&
    faceOK B p p.t' p.k 10 && faceOK B p p.t' p.k' 15)

end LJ.Screen
