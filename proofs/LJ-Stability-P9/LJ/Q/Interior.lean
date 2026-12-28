import LJ.Q.Shape
import LJ.Mesh

/-! A quadratic band contributes two powers of each participating
denominator. The inner total still needs degree 3m+1 when m ≥ 2. -/
namespace LJ.Q
open LJ.Tri LJ.Pack

def table (M : Mesh) (i j : ℕ) : Coeff :=
  fun k => patch (fun a b => M.coeff a b k) (M.size+1) i j

variable {e : Cfg} {t : Point} {u v w : Bar} {i j k : Band} {s r l d g h : ℝ}
noncomputable def angleTerm (n : ℕ) (A : Coeff) (x y z s r : ℝ) :=
  numerator (n+1) A s r (x+y-z) (x*y) * z^(n+1)

def pangleTerm (n : ℕ) (A : Coeff) (u v w : Bar) :=
  let T := u.x*v.d*w.d + v.x*u.d*w.d - w.x*u.d*v.d
  let U := u.x*v.x*(u.d*v.d)*w.d^2
  let C := u.d*v.d*w.d
  pnumQ (n+1) A u v T U C * w.x^(n+1) * (u.d*v.d)^(n-1)

theorem rep_angleTerm (hu : Coords e t u i s d) (hv : Coords e t v j r g)
    (hw : Coords e t w k l h) {n : ℕ} (hn : 0 < n) (A : Coeff) :
    Rep e t (pangleTerm n A u v w)
      (angleTerm n A (i.sq s) (j.sq r) (k.sq l) s r * (d*g*h)^(3*(n+1)+1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ht := ((((hu.num.mul hv.den).mul hw.den).add
    ((hv.num.mul hu.den).mul hw.den)).sub ((hw.num.mul hu.den).mul hv.den)).congr
    (s := (i.sq s + j.sq r - k.sq l)*(d*g*h)) (by ring)
  have hu' := (((hu.num.mul hv.num).mul (hu.den.mul hv.den)).mul (hw.den.pow 2)).congr
    (s := (i.sq s*j.sq r)*(d*g*h)^2) (by ring)
  have hh := rep_numQ hu hv ht hu' ((hu.den.mul hv.den).mul hw.den) (n+1+1) A
  apply ((hh.mul (hw.num.pow (n+1+1))).mul ((hu.den.mul hv.den).pow n)).congr
  unfold angleTerm
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring


structure Interior where
  raw : Inner
  a : Coeff
  b : Coeff
  c : Coeff

def inner (M : Mesh) (i j k : ℕ) : Interior :=
  ⟨M.inside i j k,table M i j,table M i k,table M j k⟩

namespace Interior
variable (I : Interior)

noncomputable def cost (s : Point) :=
  let x := I.raw.i.sq s.1
  let y := I.raw.j.sq s.2.1
  let z := I.raw.k.sq s.2.2;
  -(angleTerm I.raw.n I.a x y z s.1 s.2.1 + angleTerm I.raw.n I.b x z y s.1 s.2.2 +
    angleTerm I.raw.n I.c y z x s.2.1 s.2.2)

def body (u v w : Bar) :=
  -(pangleTerm I.raw.n I.a u v w + pangleTerm I.raw.n I.b u w v + pangleTerm I.raw.n I.c v w u)

theorem rep_body (hn : 0 < I.raw.n) (hu : Coords e t u I.raw.i s d)
    (hv : Coords e t v I.raw.j r g) (hw : Coords e t w I.raw.k l h) :
    Rep e t (I.body u v w) (I.cost (s,r,l) * (d*g*h)^(3*(I.raw.n+1)+1)) := by
  apply (((rep_angleTerm hu hv hw hn I.a).add
    (rep_angleTerm hu hw hv hn I.b)).add (rep_angleTerm hv hw hu hn I.c)).neg.congr
  unfold cost; dsimp only
  rw [show d*h*g = d*g*h by ring, show g*h*d = d*g*h by ring]
  ring

end Interior
end LJ.Q
