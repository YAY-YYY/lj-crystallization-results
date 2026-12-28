import LJ.Edge.Tensor

/-! Convex coordinates on a closed subbox. -/
noncomputable section
namespace LJ.Edge.Tensor
open LJ.Pack

structure Average where
  val : (Key → ℝ) → ℝ
  const (r : ℝ) : val (fun _ => r) = r
  add (f g : Key → ℝ) : val (fun i => f i + g i) = val f + val g
  scale (c : ℝ) (f : Key → ℝ) : val (fun i => c * f i) = c * val f
  mono {f g : Key → ℝ} : (∀ i, f i ≤ g i) → val f ≤ val g

namespace Average
variable (A : Average)

theorem right (f : Key → ℝ) (c : ℝ) : A.val (fun i => f i * c) = A.val f * c := by
  simp only [mul_comm _ c,A.scale]
theorem neg (f : Key → ℝ) : A.val (fun i => -f i) = -A.val f := by
  simpa using A.scale (-1) f
theorem sub (f g : Key → ℝ) : A.val (fun i => f i - g i) = A.val f - A.val g := by
  simp only [sub_eq_add_neg,A.add,A.neg]
theorem div (f : Key → ℝ) (c : ℝ) : A.val (fun i => f i / c) = A.val f / c := by
  simp only [div_eq_mul_inv,A.right]

theorem le {c : ℝ} {f : Key → ℝ} (h : ∀ i, f i ≤ c) : A.val f ≤ c :=
  (A.mono (g:=fun _ => c) h).trans_eq (A.const _)
theorem ge {c : ℝ} {f : Key → ℝ} (h : ∀ i, c ≤ f i) : c ≤ A.val f :=
  (A.const c).symm.trans_le (A.mono h)

theorem sq_aux (u v : ℝ) : 2*u*v - u^2 ≤ v^2 := by
  linarith only [sq_nonneg (v-u)]

theorem sq (f : Key → ℝ) : A.val f ^ 2 ≤ A.val (fun i => f i ^ 2) := by
  have hh := A.mono (f:=fun i => 2*A.val f*f i - (A.val f)^2)
    (g:=fun i => f i^2) (fun i => sq_aux _ _)
  rw [A.sub,A.const,A.scale] at hh
  nlinarith only [hh]

end Average

def InUnit (p : Point) :=
  p.1 ∈ Set.Icc (0:ℝ) 1 ∧ p.2.1 ∈ Set.Icc (0:ℝ) 1 ∧ p.2.2 ∈ Set.Icc (0:ℝ) 1

theorem local_in {b : Box} (hb : Valid b) {s : Point} (hs : Within b s) :
    InUnit (localPt b s) := ⟨rel_within hb.1 hs.1,rel_within hb.2.1 hs.2.1,rel_within hb.2.2 hs.2.2⟩

theorem lerp_mono {x a b c d : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (h : a ≤ c) (k : b ≤ d) :
    lerp x a b ≤ lerp x c d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.2))
    (mul_le_mul_of_nonneg_left k hx.1)

def average {p : Point} (hp : InUnit p) : Average where
  val := blend p
  const := by intro a; unfold blend lerp; ring
  add := by intro f g; unfold blend lerp; ring
  scale := by intro c f; unfold blend lerp; ring
  mono := by
    intro f g h
    exact lerp_mono hp.1
      (lerp_mono hp.2.1 (lerp_mono hp.2.2 (h _) (h _)) (lerp_mono hp.2.2 (h _) (h _)))
      (lerp_mono hp.2.1 (lerp_mono hp.2.2 (h _) (h _)) (lerp_mono hp.2.2 (h _) (h _)))

def top (w : Cell) (j : Bool) : ℕ := if j then w.k+1 else w.k
def coord (w : Cell) (j : Bool) := (top w j:ℝ) / w.n

theorem rel_lerp (w : Cell) (hw : w.lt) (s : ℝ) :
    lerp (rel w s) (coord w false) (coord w true) = s := by
  have hn := hw.pos
  simp [lerp,rel,coord,top]
  field_simp
  ring

theorem lerp_same (x a : ℝ) : lerp x a a = a := by unfold lerp; ring
theorem lerp_sum (x a b c d : ℝ) :
    lerp x (a+b) (c+d) = lerp x a c + lerp x b d := by unfold lerp;ring
theorem lerp_bilin (x a b c d : ℝ) :
    lerp x (a*(1-c)+b*c) (a*(1-d)+b*d) =
      a*(1-lerp x c d) + b*lerp x c d := by unfold lerp; ring

end LJ.Edge.Tensor
end
