import LJ.Q.Interior

/-! Outside the cutoff the longest side is a chord only. One additional
homogeneous power handles the quadratic dependence on the active bands. -/
namespace LJ.Q
open LJ.Tri LJ.Pack

structure Exterior where
  raw : Outer
  a : Coeff

def outer (M : Mesh) (i j : ℕ) : Exterior :=
  ⟨M.outside i j,table M i j⟩

namespace Exterior
variable (O : Exterior)

noncomputable def cost (s : Point) :=
  let x := O.raw.i.sq s.1
  let y := O.raw.j.sq s.2.1;
  -(numerator O.raw.m O.a s.1 s.2.1 (x+y-O.raw.third s) (x*y)) * (O.raw.D:ℝ)^(2*O.raw.m+1)

def body (u v : Bar) (h d : P) :=
  let G := nat O.raw.D*d
  let T := (u.x*v.d + v.x*u.d - nat (O.raw.H^2)*u.d*v.d)*G - h*O.raw.face u v
  let U := u.x*v.x*(u.d*v.d)*G^2
  let C := u.d*v.d*G;
  -(pnumQ O.raw.m O.a u v T U C * d^2)

variable {e : Cfg} {t : Point} {u v : Bar} {s r w d g q : ℝ}
theorem rep_body (hD : 0 < O.raw.D) (hu : Coords e t u O.raw.i s d) (hv : Coords e t v O.raw.j r g)
    {a b : P} (ha : Rep e t a (w*q)) (hb : Rep e t b q) :
    Rep e t (O.body u v a b) (O.cost (s,r,w) * (d*g*q)^(2*O.raw.m+1+2)) := by
  have hp : (0:ℝ) < O.raw.D := Nat.cast_pos.mpr hD
  let x := O.raw.i.sq s
  let y := O.raw.j.sq r
  have hh := (rep_nat O.raw.D).mul hb
  have h1 := ((((hu.num.mul hv.den).add (hv.num.mul hu.den)).sub
    (((rep_nat (O.raw.H^2)).mul hu.den).mul hv.den)).mul hh).sub (ha.mul (O.raw.rep_face hu hv w))
  have h2 := h1.congr (s := (x+y-O.raw.third (s,r,w)) * (d*g*(O.raw.D*q))) (by
    unfold Outer.third x y
    dsimp only
    push_cast
    field_simp
    ring)
  have h3 := (((hu.num.mul hv.num).mul (hu.den.mul hv.den)).mul (hh.pow 2)).congr
    (s := x*y*(d*g*(O.raw.D*q))^2) (by unfold x y; ring)
  have h4 := rep_numQ hu hv h2 h3 ((hu.den.mul hv.den).mul hh) O.raw.m O.a
  apply (h4.mul (hb.pow 2)).neg.congr
  unfold cost x y
  dsimp only
  ring

end Exterior
end LJ.Q
