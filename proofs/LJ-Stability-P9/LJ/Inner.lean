import LJ.Horner

namespace LJ.Tri
open LJ.Pack

def Band.sum (i : Band) := i.a + i.b
def product (i j : Band) := i.sum * j.sum

noncomputable def plane (i j : Band) (x y z : ℝ) :=
  (i.sum+j.sum:ℝ) * (j.sum*x + i.sum*y) - product i j * z

def pplane (i j : Band) (u v : Bar) (w d : P) :=
  nat (i.sum+j.sum) * ((nat j.sum * u.x * v.d + nat i.sum * v.x * u.d) * d) -
    nat (product i j) * w * u.d * v.d

variable {e : Cfg} {t : Point} {u v w : Bar} {i j k : Band} {s r l d g h : ℝ}
theorem rep_plane (hu : Coords e t u i s d) (hv : Coords e t v j r g)
    {a b : P} {z : ℝ} (ha : Rep e t a (z*h)) (hb : Rep e t b h) :
    Rep e t (pplane i j u v a b) (plane i j (i.sq s) (j.sq r) z * (d*g*h)) := by
  apply (((rep_nat (i.sum+j.sum)).mul
    (((((rep_nat j.sum).mul hu.num).mul hv.den).add
      (((rep_nat i.sum).mul hv.num).mul hu.den)).mul hb)).sub
    ((((rep_nat (product i j)).mul ha).mul hu.den).mul hv.den)).congr
  unfold plane
  push_cast
  ring

noncomputable def corner (n : ℕ) (A : Table) (x y z s r : ℝ) :=
  num (n+1) A s r (x+y-z) (x*y) * z^(n+1)

def pcorner (n : ℕ) (A : Table) (u v w : Bar) :=
  let T := u.x*v.d*w.d + v.x*u.d*w.d - w.x*u.d*v.d
  let U := u.x*v.x*(u.d*v.d)*w.d^2
  let C := u.d*v.d*w.d
  pnum (n+1) A u v T U C * w.x^(n+1) * (u.d*v.d)^n

theorem rep_corner (hu : Coords e t u i s d) (hv : Coords e t v j r g)
    (hw : Coords e t w k l h) (n : ℕ) (A : Table) :
    Rep e t (pcorner n A u v w)
      (corner n A (i.sq s) (j.sq r) (k.sq l) s r * (d*g*h)^(3*(n+1)+1)) := by
  have ht := ((((hu.num.mul hv.den).mul hw.den).add
    ((hv.num.mul hu.den).mul hw.den)).sub ((hw.num.mul hu.den).mul hv.den)).congr
    (s := (i.sq s + j.sq r - k.sq l)*(d*g*h)) (by ring)
  have hu' := (((hu.num.mul hv.num).mul (hu.den.mul hv.den)).mul (hw.den.pow 2)).congr
    (s := (i.sq s*j.sq r)*(d*g*h)^2) (by ring)
  have hh := rep_num hu hv ht hu' ((hu.den.mul hv.den).mul hw.den) (n+1) A
  apply ((hh.mul (hw.num.pow (n+1))).mul ((hu.den.mul hv.den).pow n)).congr
  unfold corner
  ring

structure Inner where
  n : ℕ
  i : Band
  j : Band
  k : Band
  a : Table
  b : Table
  c : Table

namespace Inner
variable (I : Inner)

noncomputable def cost (s : Point) :=
  let x := I.i.sq s.1
  let y := I.j.sq s.2.1
  let z := I.k.sq s.2.2;
  -(corner I.n I.a x y z s.1 s.2.1 + corner I.n I.b x z y s.1 s.2.2 +
    corner I.n I.c y z x s.2.1 s.2.2)

noncomputable def cut (s : Point) :=
  plane I.i I.j (I.i.sq s.1) (I.j.sq s.2.1) (I.k.sq s.2.2)

def body (u v w : Bar) :=
  -(pcorner I.n I.a u v w + pcorner I.n I.b u w v + pcorner I.n I.c v w u)

theorem rep_body (hu : Coords e t u I.i s d) (hv : Coords e t v I.j r g)
    (hw : Coords e t w I.k l h) :
    Rep e t (I.body u v w) (I.cost (s,r,l) * (d*g*h)^(3*(I.n+1)+1)) := by
  apply (((rep_corner hu hv hw I.n I.a).add
    (rep_corner hu hw hv I.n I.b)).add (rep_corner hv hw hu I.n I.c)).neg.congr
  unfold cost; dsimp only
  rw [show d*h*g = d*g*h by ring, show g*h*d = d*g*h by ring]
  ring

def test (e : Cfg) (b : Box) (a c : ℕ) : Bool :=
  let u := bar b.1 (X e) I.i
  let v := bar b.2.1 (Y e) I.j
  let w := bar b.2.2 (Z e) I.k
  clip e b (I.body u v w) (pplane I.i I.j u v w.x w.d) (3*(I.n+1)) a c

theorem sound (e : Cfg) (T : Tree) (hc : verify (I.test e) cube T = true)
    (s : Point) (hs : Within cube s) (hf : 0 ≤ I.cut s) : 0 ≤ I.cost s := by
  refine verify_sound (g := fun s => 0 ≤ I.cut s → 0 ≤ I.cost s) ?_ T valid_cube hc hs hf
  intro b a c hb hh s' hs' hf'
  unfold test at hh
  refine clip_sound (g := I.cost) (f := I.cut) ?_ ?_ ?_ ?_ hb hh hs' hf'
  · intro t ht
    exact I.rep_body (rep_bar hb.1 rep_X ht.1 I.i) (rep_bar hb.2.1 rep_Y ht.2.1 I.j)
      (rep_bar hb.2.2 rep_Z ht.2.2 I.k)
  · intro t ht
    rw [pow_one]
    have hw := rep_bar hb.2.2 (rep_Z (e := e) (t := t)) ht.2.2 I.k
    exact rep_plane (rep_bar hb.1 rep_X ht.1 I.i) (rep_bar hb.2.1 rep_Y ht.2.1 I.j) hw.num hw.den
  · unfold cost corner; fun_prop
  · unfold cut plane; fun_prop

end Inner
end LJ.Tri
