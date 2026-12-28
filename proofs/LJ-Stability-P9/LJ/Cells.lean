import LJ.Pos

/-! Closed dyadic cells in a unit cube. The nonnegative orthant maps into
each cell by a fractional linear map. Continuity supplies the far endpoints. -/
namespace LJ.Pack
open Set
structure Cell where
  k : ℕ
  n : ℕ

def Cell.lt (w : Cell) : Prop := w.k < w.n
def Cell.left (w : Cell) : Cell := ⟨2*w.k,2*w.n⟩
def Cell.right (w : Cell) : Cell := ⟨2*w.k+1,2*w.n⟩
def Cell.unit : Cell := ⟨0,1⟩
noncomputable def Cell.domain (w : Cell) : Set ℝ := Icc (w.k / (w.n:ℝ)) ((w.k+1)/(w.n:ℝ))
noncomputable def Cell.den (w : Cell) (x : ℝ) := (w.n:ℝ)*(1+x)
noncomputable def Cell.atVal (w : Cell) (x : ℝ) :=
  (w.k + (w.k+1:ℝ)*x) / w.den x

variable {w : Cell}
theorem Cell.lt.pos (h : w.lt) : 0 < (w.n:ℝ) :=
  Nat.cast_pos.mpr (Nat.zero_le w.k |>.trans_lt h)

theorem Cell.den_pos (hw : w.lt) {x : ℝ} (hx : 0 ≤ x) : 0 < w.den x :=
  mul_pos hw.pos (by linarith)

theorem Cell.extend (hw : w.lt) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x, 0 ≤ x → 0 ≤ g (w.atVal x)) : ∀ s ∈ w.domain, 0 ≤ g s := by
  have hn := hw.pos
  have he : (w.k:ℝ)/w.n < (w.k+1:ℝ)/w.n := div_lt_div_of_pos_right (by linarith) hn
  suffices hsub : Ico ((w.k:ℝ)/w.n) ((w.k+1:ℝ)/w.n) ⊆ {s | 0 ≤ g s} by
    have hc := closure_minimal hsub (isClosed_le continuous_const hg)
    rw [closure_Ico he.ne] at hc
    exact fun _ hs => hc hs
  intro s hs
  have hl := (div_le_iff₀ hn).mp hs.1
  have hu := (lt_div_iff₀ hn).mp hs.2
  let t := (s*w.n-w.k) / (w.k + 1 - s*w.n)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)
  have heq : w.atVal t = s := by
    rw [atVal,div_eq_iff (den_pos hw ht).ne']
    unfold den t
    have h₁ := sub_pos.mpr hu
    field_simp
    ring
  rw [← heq]
  exact h t ht

theorem Cell.split (hw : w.lt) {s : ℝ} (hs : s ∈ w.domain) :
    s ∈ w.left.domain ∨ s ∈ w.right.domain := by
  have hn := hw.pos
  have hl := (div_le_iff₀ hn).mp hs.1
  have hu := (le_div_iff₀ hn).mp hs.2
  simp only [left,right,domain,mem_Icc]
  push_cast
  have hn' : 0 < 2*(w.n:ℝ) := by positivity
  simp only [div_le_iff₀ hn',le_div_iff₀ hn']
  rcases le_total (s*(2*w.n)) (2*w.k+1:ℝ) with h|h
  · exact .inl ⟨by linarith,h⟩
  · exact .inr ⟨h,by linarith⟩

abbrev Box := Cell × Cell × Cell
def Valid (b : Box) := b.1.lt ∧ b.2.1.lt ∧ b.2.2.lt
def Within (b : Box) (s : Point) :=
  s.1 ∈ b.1.domain ∧ s.2.1 ∈ b.2.1.domain ∧ s.2.2 ∈ b.2.2.domain
def cube : Box := (Cell.unit,Cell.unit,Cell.unit)
noncomputable def mapPt (b : Box) (t : Point) : Point :=
  (b.1.atVal t.1,b.2.1.atVal t.2.1,b.2.2.atVal t.2.2)
noncomputable def den (b : Box) (t : Point) :=
  b.1.den t.1 * b.2.1.den t.2.1 * b.2.2.den t.2.2

variable {b : Box} {t s : Point}

theorem den_pos (hb : Valid b) (ht : pointOK t) : 0 < den b t :=
  mul_pos (mul_pos (Cell.den_pos hb.1 ht.1) (Cell.den_pos hb.2.1 ht.2.1))
    (Cell.den_pos hb.2.2 ht.2.2)

theorem box_extend (hb : Valid b) {g : Point → ℝ} (hg : Continuous g)
    (h : ∀ t, pointOK t → 0 ≤ g (mapPt b t)) (hs : Within b s) : 0 ≤ g s := by
  rcases s with ⟨x,y,z⟩
  refine Cell.extend hb.1 (g := fun u => g (u,y,z)) (hg.comp (continuous_id.prodMk continuous_const))
    ?_ x hs.1
  intro u hu
  refine Cell.extend hb.2.1 (g := fun v => g (b.1.atVal u,v,z))
    (hg.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))) ?_ y hs.2.1
  intro v hv
  refine Cell.extend hb.2.2 (g := fun w => g (b.1.atVal u,b.2.1.atVal v,w))
    (hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) ?_ z hs.2.2
  exact fun w hw => h (u,v,w) ⟨hu,hv,hw⟩

def chop (b : Box) (axis : ℕ) (f : Cell → Cell) : Box :=
  match axis with
  | 0 => (f b.1,b.2)
  | 1 => (b.1,f b.2.1,b.2.2)
  | _+2 => (b.1,b.2.1,f b.2.2)

theorem chop_valid (hb : Valid b) (i : ℕ) :
    Valid (chop b i Cell.left) ∧ Valid (chop b i Cell.right) := by
  rcases i with _|_|i <;>
    simp only [Valid,chop,Cell.left,Cell.right,Cell.lt] at * <;> omega

theorem chop_covers (hb : Valid b) (i : ℕ) (hs : Within b s) :
    Within (chop b i Cell.left) s ∨ Within (chop b i Cell.right) s := by
  rcases i with _|_|i
  · exact (Cell.split hb.1 hs.1).imp (fun h => ⟨h,hs.2⟩) (fun h => ⟨h,hs.2⟩)
  · exact (Cell.split hb.2.1 hs.2.1).imp
      (fun h => ⟨hs.1,h,hs.2.2⟩) (fun h => ⟨hs.1,h,hs.2.2⟩)
  · exact (Cell.split hb.2.2 hs.2.2).imp
      (fun h => ⟨hs.1,hs.2.1,h⟩) (fun h => ⟨hs.1,hs.2.1,h⟩)

inductive Tree
  | leaf : ℕ → ℕ → Tree
  | split : ℕ → Tree → Tree → Tree

def verify (f : Box → ℕ → ℕ → Bool) (b : Box) : Tree → Bool
  | .leaf u v => f b u v
  | .split i l r => verify f (chop b i Cell.left) l && verify f (chop b i Cell.right) r

theorem verify_sound {f : Box → ℕ → ℕ → Bool} {g : Point → Prop}
    (hf : ∀ b u v, Valid b → f b u v = true → ∀ s, Within b s → g s)
    (T : Tree) (hb : Valid b) (h : verify f b T = true) (hs : Within b s) : g s := by
  induction T generalizing b with
  | leaf u v => exact hf b u v hb h s hs
  | split i l r hl hr =>
    rw [verify,Bool.and_eq_true] at h
    exact (chop_covers hb i hs).elim (hl (chop_valid hb i).1 h.1) (hr (chop_valid hb i).2 h.2)

theorem unit_cube {x y z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) : Within cube (x,y,z) := by
  simpa [Within,cube,Cell.domain,Cell.unit] using And.intro hx (And.intro hy hz)

theorem valid_cube : Valid cube := by
  simp [Valid,cube,Cell.lt,Cell.unit]

end LJ.Pack
