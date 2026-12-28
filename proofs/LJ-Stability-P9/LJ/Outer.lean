import LJ.Inner

/-! A third squared length beyond the cut-off. A tangent bound for the
triangle inequality parametrises an enlarged closed interval in one step. -/
namespace LJ.Tri
open LJ.Pack

structure Outer where
  m : ℕ
  i : Band
  j : Band
  H : ℕ
  a : Table

namespace Outer
variable (O : Outer)
def D := product O.i O.j

noncomputable def cut (s : Point) :=
  plane O.i O.j (O.i.sq s.1) (O.j.sq s.2.1) ((O.H:ℝ)^2)

noncomputable def third (s : Point) := (O.H:ℝ)^2 + s.2.2 * O.cut s / O.D

noncomputable def cost (s : Point) :=
  let x := O.i.sq s.1
  let y := O.j.sq s.2.1;
  -(num O.m O.a s.1 s.2.1 (x+y-O.third s) (x*y)) * (O.D:ℝ)^(2*O.m+1)

def face (u v : Bar) :=
  pplane O.i O.j u v (nat (O.H^2)) 1

def body (u v : Bar) (h d : P) :=
  let G := nat O.D*d
  let T := (u.x*v.d + v.x*u.d - nat (O.H^2)*u.d*v.d)*G - h*O.face u v
  let U := u.x*v.x*(u.d*v.d)*G^2
  let C := u.d*v.d*G;
  -(pnum O.m O.a u v T U C * d)

variable {e : Cfg} {t : Point} {u v : Bar} {s r w d g q : ℝ}
theorem rep_face (hu : Coords e t u O.i s d) (hv : Coords e t v O.j r g) (w : ℝ) :
    Rep e t (O.face u v) (O.cut (s,r,w)*(d*g)) := by
  have hp := rep_plane hu hv
    ((rep_nat (O.H^2)).congr (s := (O.H:ℝ)^2*1) (by simp)) rep_one
  rw [mul_one] at hp
  exact hp

theorem rep_body (hD : 0 < O.D) (hu : Coords e t u O.i s d) (hv : Coords e t v O.j r g)
    {a b : P} (ha : Rep e t a (w*q)) (hb : Rep e t b q) :
    Rep e t (O.body u v a b) (O.cost (s,r,w) * (d*g*q)^(2*O.m+1+1)) := by
  have hp : (0:ℝ) < O.D := Nat.cast_pos.mpr hD
  let x := O.i.sq s
  let y := O.j.sq r
  have hh := (rep_nat O.D).mul hb
  have h1 := ((((hu.num.mul hv.den).add (hv.num.mul hu.den)).sub
    (((rep_nat (O.H^2)).mul hu.den).mul hv.den)).mul hh).sub (ha.mul (O.rep_face hu hv w))
  have h2 := h1.congr (s := (x+y-O.third (s,r,w)) * (d*g*(O.D*q))) (by
    unfold third x y
    dsimp only
    push_cast
    field_simp
    ring)
  have h3 := (((hu.num.mul hv.num).mul (hu.den.mul hv.den)).mul (hh.pow 2)).congr
    (s := x*y*(d*g*(O.D*q))^2) (by unfold x y; ring)
  have h4 := rep_num hu hv h2 h3 ((hu.den.mul hv.den).mul hh) O.m O.a
  apply (h4.mul hb).neg.congr
  unfold cost x y
  dsimp only
  ring

def test (e : Cfg) (b : Box) (a c : ℕ) : Bool :=
  let u := bar b.1 (X e) O.i
  let v := bar b.2.1 (Y e) O.j
  let w := b.2.2
  clip e b (O.body u v (w.hi (Z e)) (w.d (Z e))) (O.face u v * w.d (Z e)) (2*O.m+1) a c

theorem sound (hD : 0 < O.D) (e : Cfg) (T : Tree) (hc : verify (O.test e) cube T = true)
    (s : Point) (hs : Within cube s) (hf : 0 ≤ O.cut s) : 0 ≤ O.cost s := by
  refine verify_sound (g := fun s => 0 ≤ O.cut s → 0 ≤ O.cost s) ?_ T valid_cube hc hs hf
  intro b a c hb hh s' hs' hf'
  unfold test at hh
  refine clip_sound (g := O.cost) (f := O.cut) ?_ ?_ ?_ ?_ hb hh hs' hf'
  · intro t ht
    exact O.rep_body hD (rep_bar hb.1 rep_X ht.1 O.i) (rep_bar hb.2.1 rep_Y ht.2.1 O.j)
      (rep_Z.hi hb.2.2 ht.2.2) (rep_Z.d _)
  · intro t ht
    rw [pow_one]
    apply ((O.rep_face (rep_bar hb.1 rep_X ht.1 O.i)
      (rep_bar hb.2.1 rep_Y ht.2.1 O.j) (b.2.2.atVal t.2.2)).mul (rep_Z.d b.2.2)).congr
    unfold mapPt den
    ring
  · unfold cost third cut plane; fun_prop
  · unfold cut plane; fun_prop

end Outer
end LJ.Tri
