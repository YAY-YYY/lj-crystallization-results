import LJ.Tight.Compose

/-! A bivariate check over one radial interval and half of its allowed angle range. -/
namespace LJ.Stability.Bond.Refined.Cert
open Finset
open scoped Classical RealInnerProductSpace

open LJ.Pack

variable {e : Cfg} {t : Point} {l h : ℤ} {X Z : P} {x z : ℝ}

def finish (X Z V W : P) (B : Triple) :=
  X^10 * (B.p*W^2 + V*W*B.q + (3*V^2-W^2)*B.r) -
  int (12*T)*V*W*(int (S^7)*X^6*Z^12-int (S^13)*Z^18) +
  int G*(int (S^12)*X*Z^17-int (2*S^6)*X^7*Z^11)*W^2

theorem rep_finish {V W : P} {s w : ℝ} {ps : List Row} {B : Triple}
    (hx : Rep e t X (x*z)) (hz : Rep e t Z z)
    (hv : Rep e t V (s*w)) (hw : Rep e t W w)
    (hc : Captures e t B z (total ps x)) :
    Rep e t (finish X Z V W B) (res ps x s*z^18*w^2) := by
  obtain ⟨p,q,r,hp,hq,hr,he⟩ := hc
  have h0 := (hx.pow 10).mul (((hp.mul (hw.pow 2)).add ((hv.mul hw).mul hq)).add
    ((((rep_num 3).mul (hv.pow 2)).sub (hw.pow 2)).mul hr))
  have h1 := (((rep_int (12*T)).mul hv).mul hw).mul
    ((((rep_int (S^7)).mul (hx.pow 6)).mul (hz.pow 12)).sub
      ((rep_int (S^13)).mul (hz.pow 18)))
  have h2 := ((rep_int G).mul ((((rep_int (S^12)).mul hx).mul (hz.pow 17)).sub
      (((rep_int (2*S^6)).mul (hx.pow 7)).mul (hz.pow 11)))).mul (hw.pow 2)
  apply ((h0.sub h1).add h2).congr
  unfold res
  push_cast
  linear_combination x^10 * z^10 * w^2 * he s

def cfg : Cfg := ⟨640,21⟩

def rad (l h : ℤ) : P := int l + int h*Pack.X cfg
def base : P := 1 + Pack.X cfg
def upper (h : ℤ) (X Z : P) : P := if h ≤ 2*D then X else int (2*D)*Z
def py (j : ℕ) : P := int (↑j) + int (↑j+1)*Pack.Y cfg

def poly (ps : List Row) (l h : ℤ) (j : ℕ) :=
  let X := rad l h
  let Z := base
  let U := int (2*D)*Z
  let W := 2*U*(1+Pack.Y cfg)
  let V := py j * (U + upper h X Z) - W
  finish X Z V W (combine X Z l h ps)

def passed (ps : List Row) (l h : ℤ) (j : ℕ) : Bool := check cfg (poly ps l h j)
def segment (ps : List Row) (l h : ℤ) : Bool :=
  l < h && ps.all (allowed l h) && passed ps l h 0 && passed ps l h 1

end LJ.Stability.Bond.Refined.Cert
