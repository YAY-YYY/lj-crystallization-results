import LJ.Clip

/-! Bilinear interpolation in squared distances, followed by homogeneous
evaluation of an odd-degree polynomial with even and odd parts paired. -/
namespace LJ.Tri
open LJ.Pack Finset

structure Band where
  a : ℕ
  b : ℕ
deriving DecidableEq

noncomputable def Band.sq (i : Band) (x : ℝ) := (i.a:ℝ)^2*(1-x) + (i.b:ℝ)^2*x

/-- The four coefficients at the corners of a rectangle. -/
structure Quad where
  aa : ℤ
  ab : ℤ
  ba : ℤ
  bb : ℤ
deriving DecidableEq

def corners (f : ℕ → ℕ → ℤ) (i j : ℕ) : Quad :=
  ⟨f i j, f i (j+1), f (i+1) j, f (i+1) (j+1)⟩

noncomputable def Quad.ev (A : Quad) (s t : ℝ) : ℝ :=
  A.aa*((1-s)*(1-t)) + A.ab*((1-s)*t) + A.ba*(s*(1-t)) + A.bb*(s*t)

structure Bar where
  lo : P
  hi : P
  d : P
  x : P

def bar (w : Cell) (u : P) (i : Band) : Bar :=
  let l := w.lo u
  let h := w.hi u
  ⟨l,h,w.d u,nat (i.a^2)*l + nat (i.b^2)*h⟩

def Quad.pack (A : Quad) (u v : Bar) :=
  int A.aa * (u.lo*v.lo) + int A.ab * (u.lo*v.hi) +
  int A.ba * (u.hi*v.lo) + int A.bb * (u.hi*v.hi)

structure Coords (e : Cfg) (t : Point) (u : Bar) (i : Band) (s d : ℝ) : Prop where
  lo : Rep e t u.lo ((1-s)*d)
  hi : Rep e t u.hi (s*d)
  den : Rep e t u.d d
  num : Rep e t u.x (i.sq s*d)

variable {e : Cfg} {t : Point} {u v : Bar} {i j : Band} {s r d g : ℝ}

theorem rep_bar {w : Cell} (hw : w.lt) {p : P} (hp : Rep e t p r)
    (hr : 0 ≤ r) (i : Band) : Coords e t (bar w p i) i (w.atVal r) (w.den r) := by
  refine ⟨hp.lo hw hr,hp.hi hw hr,hp.d _,?_⟩
  apply (((rep_nat (i.a^2)).mul (hp.lo hw hr)).add
    ((rep_nat (i.b^2)).mul (hp.hi hw hr))).congr
  unfold Band.sq
  push_cast
  ring

theorem rep_quad (hu : Coords e t u i s d) (hv : Coords e t v j r g) (A : Quad) :
    Rep e t (A.pack u v) (A.ev s r*(d*g)) := by
  apply (((((rep_int A.aa).mul (hu.lo.mul hv.lo)).add
    ((rep_int A.ab).mul (hu.lo.mul hv.hi))).add
    ((rep_int A.ba).mul (hu.hi.mul hv.lo))).add
    ((rep_int A.bb).mul (hu.hi.mul hv.hi))).congr
  unfold Quad.ev
  ring

def phorner (T U : P) (f : ℕ → P) : ℕ → P
  | 0 => f 0
  | n+1 => f 0 * U^(n+1) + T * phorner T U (fun i => f (i+1)) n

noncomputable def horner (T U : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n+1 => f 0 * U^(n+1) + T * horner T U (fun i => f (i+1)) n

theorem horner_sum (T U : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    horner T U f m = ∑ j ∈ range (m+1), f j * T^j * U^(m-j) := by
  induction m generalizing f with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,sum_range_succ' (n := n+1),add_comm (∑ _ ∈ range (n+1), _),mul_sum]
    simp only [Nat.add_sub_add_right,Nat.sub_zero,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_succ]; ring

theorem rep_horner {A B : P} {T U c d : ℝ} {f : ℕ → P} {h : ℕ → ℝ}
    (ha : Rep e t A (T*c^2)) (hb : Rep e t B (U*c^2))
    (hf : ∀ i, Rep e t (f i) (h i*d*c)) (m : ℕ) :
    Rep e t (phorner A B f m) (horner T U h m * d * c^(2*m+1)) := by
  induction m generalizing f h with
  | zero => simpa [phorner,horner] using hf 0
  | succ n ih =>
    rw [phorner,horner]
    have H := ih (f := fun i => f (i+1)) (h := fun i => h (i+1)) (fun i => hf (i+1))
    apply (((hf 0).mul (hb.pow (n+1))).add (ha.mul H)).congr
    rw [mul_pow,← pow_mul]
    ring

abbrev Table := ℕ → Quad

noncomputable def num (m : ℕ) (A : Table) (s r T U : ℝ) :=
  horner (T^2) U (fun j => (A (2*j)).ev s r + (A (2*j+1)).ev s r * T) m

def pnum (m : ℕ) (A : Table) (u v : Bar) (T U C : P) :=
  phorner (T^2) U (fun j => (A (2*j)).pack u v * C + (A (2*j+1)).pack u v * T) m

theorem rep_num (hu : Coords e t u i s d) (hv : Coords e t v j r g)
    {a b l : P} {T U c : ℝ}
    (ha : Rep e t a (T*c)) (hb : Rep e t b (U*c^2)) (hl : Rep e t l c)
    (m : ℕ) (A : Table) :
    Rep e t (pnum m A u v a b l) (num m A s r T U * (d*g) * c^(2*m+1)) := by
  refine rep_horner ((ha.pow 2).congr (mul_pow _ _ _)) hb ?_ m
  intro k
  apply (((rep_quad hu hv (A (2*k))).mul hl).add
      ((rep_quad hu hv (A (2*k+1))).mul ha)).congr
  ring

section
variable {α : Type} [TopologicalSpace α] {a b c d : α → ℝ}

@[fun_prop] theorem Band.cont (i : Band) (ha : Continuous a) :
    Continuous fun x => i.sq (a x) := by unfold sq; fun_prop

@[fun_prop] theorem Quad.cont (A : Quad) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => A.ev (a x) (b x) := by unfold ev; fun_prop

@[fun_prop] theorem num_cont (m : ℕ) (A : Table) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => num m A (a x) (b x) (c x) (d x) := by
  simp only [num,horner_sum]
  fun_prop
end

end LJ.Tri
