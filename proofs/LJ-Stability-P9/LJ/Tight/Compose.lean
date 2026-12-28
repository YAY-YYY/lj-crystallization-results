import LJ.Tight.Piece

/-! Collect the three angular coefficients before substituting an angle interval. -/
namespace LJ.Stability.Bond.Refined.Cert
open Finset
open scoped Classical RealInnerProductSpace

open LJ.Pack

variable {e : Cfg} {t : Point} {l h : ℤ} {X Z : P} {x z : ℝ}

def t0 (X Z U W : P) (R : ℤ) :=
  int (24*R^2)*X^2*Z^2 * (U^2 + int (2*C^2)*Z^2*W - W^2)
def t1 (X Z U W : P) (R : ℤ) :=
  int (4*R)*X*Z * (U^3 + int (3*C^2)*Z^2*W^2 - W^3)
def t2 (Z U W : P) := U^4 + int (4*C^2)*Z^2*W^3 - W^4

section
variable {R : ℤ} {U W : P} {u w : ℝ}

theorem rep_t0 (hx : Rep e t X (x*z)) (hz : Rep e t Z z)
    (hu : Rep e t U (u*z^2)) (hw : Rep e t W (w*z^2)) :
    Rep e t (t0 X Z U W R) (m0 C R x u w*z^8) := by
  have h0 := ((rep_int (24*R^2)).mul (hx.pow 2)).mul (hz.pow 2)
  have h1 := ((rep_int (2*C^2)).mul (hz.pow 2)).mul hw
  apply (h0.mul (((hu.pow 2).add h1).sub (hw.pow 2))).congr
  unfold m0
  push_cast
  ring

theorem rep_t1 (hx : Rep e t X (x*z)) (hz : Rep e t Z z)
    (hu : Rep e t U (u*z^2)) (hw : Rep e t W (w*z^2)) :
    Rep e t (t1 X Z U W R) (m1 C R x u w*z^8) := by
  have h0 := ((rep_int (4*R)).mul hx).mul hz
  have h1 := ((rep_int (3*C^2)).mul (hz.pow 2)).mul (hw.pow 2)
  apply (h0.mul (((hu.pow 3).add h1).sub (hw.pow 3))).congr
  unfold m1
  push_cast
  ring

theorem rep_t2 (hz : Rep e t Z z) (hu : Rep e t U (u*z^2)) (hw : Rep e t W (w*z^2)) :
    Rep e t (t2 Z U W) (m2 C R x u w*z^8) := by
  have h1 := ((rep_int (4*C^2)).mul (hz.pow 2)).mul (hw.pow 3)
  apply (((hu.pow 4).add h1).sub (hw.pow 4)).congr
  unfold m2
  push_cast
  ring

end

structure Triple where
  p : P
  q : P
  r : P

def Triple.add (u v : Triple) : Triple := ⟨u.p+v.p,u.q+v.q,u.r+v.r⟩

def Captures (e : Cfg) (t : Point) (B : Triple) (z : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ b₀ b₁ b₂ : ℝ, Rep e t B.p b₀ ∧ Rep e t B.q b₁ ∧ Rep e t B.r b₂ ∧
    ∀ s, b₀ + s*b₁ + (3*s^2-1)*b₂ = F s * z^8

def encode (X Z : P) (l h : ℤ) (p : Row) : Triple :=
  let U := cap X Z p.R A l h
  let W := cap X Z p.R C l h
  let m := t0 X Z U W p.R
  let n := t1 X Z U W p.R
  let l' := t2 Z U W
  ⟨int (4*p.u)*m,int (4*p.v)*(m-n),int p.w*(2*m-6*n+3*l')⟩

theorem rep_encode {p : Row} (hi : allowed l h p = true)
    (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) (hx : Rep e t X (x*z)) (hz : Rep e t Z z) :
    Captures e t (encode X Z l h p) z (atom p x) := by
  rw [allowed,Bool.and_eq_true] at hi
  have hu := rep_cap A_nn hl hh hi.1 hx hz
  have hw := rep_cap C_nn hl hh hi.2 hx hz
  have hm := rep_t0 (R:=p.R) hx hz hu hw
  have hn := rep_t1 (R:=p.R) hx hz hu hw
  have hb := rep_t2 (R:=p.R) (x:=x) hz hu hw
  refine ⟨_,_,_,(rep_int (4*p.u)).mul hm,(rep_int (4*p.v)).mul (hm.sub hn),
    (rep_int p.w).mul ((((rep_num 2).mul hm).sub ((rep_num 6).mul hn)).add
      ((rep_num 3).mul hb)),?_⟩
  intro s
  simp only [atom,term]
  push_cast
  ring

def combine (X Z : P) (l h : ℤ) : List Row → Triple
  | [] => ⟨0,0,0⟩
  | p :: ps => (encode X Z l h p).add (combine X Z l h ps)

theorem rep_combine {ps : List Row} (hi : ps.all (allowed l h) = true)
    (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) (hx : Rep e t X (x*z)) (hz : Rep e t Z z) :
    Captures e t (combine X Z l h ps) z (total ps x) := by
  induction ps with
  | nil => exact ⟨0,0,0,rep_zero,rep_zero,rep_zero,fun s => by simp [total]⟩
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hi
    obtain ⟨_,_,_,h₁,h₂,h₃,hm⟩ := rep_encode hi.1 hl hh hx hz
    obtain ⟨_,_,_,g₁,g₂,g₃,hn⟩ := ih hi.2
    refine ⟨_,_,_,h₁.add g₁,h₂.add g₂,h₃.add g₃,?_⟩
    intro s
    have he : total (p::ps) x s = atom p x s + total ps x s := by simp [total]
    rw [he,add_mul,← hm,← hn]
    ring

end LJ.Stability.Bond.Refined.Cert
