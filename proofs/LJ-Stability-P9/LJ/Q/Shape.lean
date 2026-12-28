import LJ.Horner

/-! A third vector on each band contributes s*(1-s) times that vector.
Expanding the two vectors gives a 3 by 3 array. It is important that the
same array be used for angular costs and for the diagonal fees. -/
namespace LJ.Q
open LJ.Tri LJ.Pack

structure Patch where
  base : Quad
  ca : ℤ
  cb : ℤ
  ac : ℤ
  bc : ℤ
  cc : ℤ

def patch (f : ℕ → ℕ → ℤ) (o i j : ℕ) : Patch :=
  ⟨corners f i j, f (o+i) j, f (o+i) (j+1), f i (o+j), f (i+1) (o+j), f (o+i) (o+j)⟩

noncomputable def Patch.ev (A : Patch) (s t : ℝ) :=
  A.base.ev s t + s*(1-s)*(A.ca*(1-t)+A.cb*t) +
    t*(1-t)*(A.ac*(1-s)+A.bc*s) + A.cc*(s*(1-s))*(t*(1-t))

def Patch.pack (A : Patch) (u v : Bar) :=
  let f := u.lo*u.hi
  let g := v.lo*v.hi
  A.base.pack u v*(u.d*v.d) + f*((int A.ca*v.lo+int A.cb*v.hi)*v.d) +
    g*((int A.ac*u.lo+int A.bc*u.hi)*u.d) + int A.cc*f*g

variable {e : Cfg} {t : Point} {u v : Bar} {i j : Band} {s r d g : ℝ}

theorem rep_patch (hu : Coords e t u i s d) (hv : Coords e t v j r g) (A : Patch) :
    Rep e t (A.pack u v) (A.ev s r * (d*g)^2) := by
  have h := (rep_quad hu hv A.base).mul (hu.den.mul hv.den)
  have hf := hu.lo.mul hu.hi
  have hg := hv.lo.mul hv.hi
  have hs := hf.mul ((((rep_int A.ca).mul hv.lo).add ((rep_int A.cb).mul hv.hi)).mul hv.den)
  have ht := hg.mul ((((rep_int A.ac).mul hu.lo).add ((rep_int A.bc).mul hu.hi)).mul hu.den)
  apply (((h.add hs).add ht).add (((rep_int A.cc).mul hf).mul hg)).congr
  unfold Patch.ev
  ring

abbrev Coeff := ℕ → Patch

noncomputable def numerator (m : ℕ) (A : Coeff) (s r T U : ℝ) :=
  horner (T^2) U (fun j => (A (2*j)).ev s r + (A (2*j+1)).ev s r * T) m

def pnumQ (m : ℕ) (A : Coeff) (u v : Bar) (T U C : P) :=
  phorner (T^2) U (fun j => (A (2*j)).pack u v * C + (A (2*j+1)).pack u v * T) m

theorem rep_numQ (hu : Coords e t u i s d) (hv : Coords e t v j r g)
    {a b l : P} {T U c : ℝ}
    (ha : Rep e t a (T*c)) (hb : Rep e t b (U*c^2)) (hl : Rep e t l c)
    (m : ℕ) (A : Coeff) :
    Rep e t (pnumQ m A u v a b l) (numerator m A s r T U * (d*g)^2 * c^(2*m+1)) := by
  refine rep_horner ((ha.pow 2).congr (mul_pow _ _ _)) hb ?_ m
  intro k
  apply (((rep_patch hu hv (A (2*k))).mul hl).add
      ((rep_patch hu hv (A (2*k+1))).mul ha)).congr
  ring

section
variable {α : Type} [TopologicalSpace α] {a b c d : α → ℝ}

@[fun_prop] theorem Patch.cont (A : Patch) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => A.ev (a x) (b x) := by unfold ev; fun_prop

@[fun_prop] theorem num_cont (m : ℕ) (A : Coeff) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => numerator m A (a x) (b x) (c x) (d x) := by
  simp only [numerator,horner_sum]
  fun_prop
end

end LJ.Q
