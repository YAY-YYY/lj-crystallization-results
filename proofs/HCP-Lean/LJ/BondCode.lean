import LJ.Panel

/-! Signed affine forms and nonuniform lower bounds on individual nearest bonds. -/
namespace LJ.Screen

structure Lin where
  a : Int
  c : Vec Int

def Lin.plus (a b : Lin) : Lin :=
  ⟨a.a+b.a, ⟨a.c.x+b.c.x, a.c.y+b.c.y, a.c.j+b.c.j, a.c.m+b.c.m, a.c.n+b.c.n, a.c.d+b.c.d⟩⟩

def Lin.times (r : Int) (a : Lin) : Lin :=
  ⟨r*a.a, ⟨r*a.c.x, r*a.c.y, r*a.c.j, r*a.c.m, r*a.c.n, r*a.c.d⟩⟩

def Lin.shift (a : Lin) (b : Int) : Lin := ⟨a.a+b,a.c⟩

def Lin.sumAt (c : Vec Int) (x : Nat6) :=
  c.x*x.x+c.y*x.y+c.j*x.j+c.m*x.m+c.n*x.n+c.d*x.d

def edge (l r : Nat) (v : Int) := min (v*l) (v*r)
def peak (l r : Nat) (v : Int) := max (v*l) (v*r)

def Lin.top (B : Box) (z : Lin) :=
  z.a+peak B.l.x B.r.x z.c.x+
    peak B.l.y B.r.y z.c.y+
    peak B.l.j B.r.j z.c.j+
    peak B.l.m B.r.m z.c.m+
    peak B.l.n B.r.n z.c.n+
    peak B.l.d B.r.d z.c.d

def Lin.neg (z : Lin) : Lin := z.times (-1)

def Lin.size (B : Box) (z : Lin) := max (z.top B) (z.neg.top B)

def Hold.line (w : Hold) : Lin :=
  Lin.times (16*(G:Int)^2)
    ⟨(G:Int)*((w.up:Int)-738*S)-w.dn,
    ⟨(w.p.x:Int)-w.n.x, (w.p.y:Int)-w.n.y, (w.p.j:Int)-w.n.j, (w.p.m:Int)-w.n.m, (w.p.n:Int)-w.n.n, (w.p.d:Int)-w.n.d⟩⟩

def Box.zl (B : Box) := max B.l.y (B.l.x+B.l.y-B.r.d)
def Box.zr (B : Box) := B.r.x+B.r.y-B.l.d
def Box.wl (B : Box) := max 760384 (B.l.m+B.l.n+B.l.d-B.r.j)
def Box.wr (B : Box) := B.r.m+B.r.n+B.r.d-B.l.j

/-- Nonnegative curvature of V(q) - μ(q-0.943)² at the grid point. -/
def curved (μ t : Nat) := decide (2*μ*t^8 + 24*t^3*G^5 ≤ 42*G^8)

/-- Tangent at t, evaluated at x. Division is toward minus infinity. -/
def tanVal (μ t x : Nat) : Int :=
  let g : Int := G
  let r : Int := t
  let y : Int := x
  (H:Int)*g^3*((g^3-2*r^3)*r+6*(r^3-g^3)*(y-r))/r^7 -
    16*(S:Int)*g*μ*(r-943000)*(2*y-943000-r)

def lower (μ l r t : Nat) (p : Int) : Int :=
  let right := tanVal μ r r + p*r
  if curved μ l then
    let z := if t > 0 ∧ curved μ t then t else l
    min (min (tanVal μ z l + p*l) (tanVal μ z r + p*r)) right
  else min (tanVal μ l l + p*l) right

/-- Packed numbers are only hints for contact points. Every choice is sound. -/
def anchor (a i : Nat) := a / 16777216^i % 16777216

structure Plan where
  mode : Nat
  u : Int
  v : Int
  hc : Nat
  dc : Nat
  b : Nat
  t : Nat
  t' : Nat
  k : Nat
  k' : Nat
  tz : Int
  tw : Int
  a : Nat

def Plan.mu (p : Plan) := if p.mode = 0 then 0 else 4
def Plan.mz (p : Plan) := if p.mode = 1 then 4 else 0
def Plan.mw (p : Plan) := if p.mode ≤ 1 then 0 else 4
def Plan.goal (p : Plan) : Int :=
  if p.mode = 0 then -8593*((H:Int)/1000) else -8629*((H:Int)/1000)
def diagonal (B : Box) (p : Plan) : Lin :=
  let z := p.tz*16*(G:Int)^2
  let w := p.tw*16*(G:Int)^2
  ⟨lower p.mz B.zl B.zr (anchor p.a 0) (-z) +
    lower p.mw B.wl B.wr (anchor p.a 1) (-w), ⟨z,z,-w,w,w,w-z⟩⟩

def finish (B : Box) (p : Plan) (i : Nat) (z : Lin) : Int :=
  z.a +
  lower p.mu B.l.x B.r.x (anchor p.a (i+2)) z.c.x +
  lower p.mu B.l.y B.r.y (anchor p.a (i+3)) z.c.y +
  lower p.mu B.l.j B.r.j (anchor p.a (i+4)) z.c.j +
  lower p.mu B.l.m B.r.m (anchor p.a (i+5)) z.c.m +
  lower p.mu B.l.n B.r.n (anchor p.a (i+6)) z.c.n +
  edge B.l.d B.r.d z.c.d

end LJ.Screen
