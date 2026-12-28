import LJ.Cells

namespace LJ.Pack

def nat (n : ℕ) : P := int n

theorem rep_nat {e : Cfg} {t : Point} (n : ℕ) : Rep e t (nat n) (n:ℝ) :=
  (rep_int (n:ℤ)).congr (by simp)

def Cell.d (w : Cell) (x : P) := nat w.n * (1+x)
def Cell.hi (w : Cell) (x : P) := nat w.k + nat (w.k+1) * x
def Cell.lo (w : Cell) (x : P) := nat (w.n-w.k) + nat (w.n-(w.k+1)) * x
def pden (e : Cfg) (b : Box) :=
  b.1.d (X e) * b.2.1.d (Y e) * b.2.2.d (Z e)

variable {e : Cfg} {t : Point} {p q : P} {r : ℝ} {w : Cell} {b : Box}

theorem Rep.d (h : Rep e t p r) (w : Cell) : Rep e t (w.d p) (w.den r) :=
  (rep_nat _).mul (rep_one.add h)

theorem Rep.hi (h : Rep e t p r) (hw : w.lt) (hr : 0 ≤ r) :
    Rep e t (w.hi p) (w.atVal r * w.den r) := by
  apply ((rep_nat _).add ((rep_nat _).mul h)).congr
  rw [Cell.atVal,div_mul_cancel₀ _ (Cell.den_pos hw hr).ne']
  push_cast; rfl

theorem Rep.lo (h : Rep e t p r) (hw : w.lt) (hr : 0 ≤ r) :
    Rep e t (w.lo p) ((1-w.atVal r) * w.den r) := by
  apply ((rep_nat _).add ((rep_nat _).mul h)).congr
  rw [sub_mul,one_mul,Cell.atVal,div_mul_cancel₀ _ (Cell.den_pos hw hr).ne']
  rw [Nat.cast_sub (show w.k ≤ w.n from Nat.le_of_lt hw),Nat.cast_sub (show w.k+1 ≤ w.n from hw)]
  unfold Cell.den; push_cast; ring

theorem rep_den (e : Cfg) (t : Point) (b : Box) : Rep e t (pden e b) (den b t) :=
  ((rep_X.d _).mul (rep_Y.d _)).mul (rep_Z.d _)

def Represents (e : Cfg) (b : Box) (p : P) (n : ℕ) (g : Point → ℝ) : Prop :=
  ∀ t, pointOK t → Rep e t p (g (mapPt b t) * (den b t)^n)

theorem Represents.sound {g : Point → ℝ} {n : ℕ}
    (h : Represents e b p n g) (hg : Continuous g) (hb : Valid b)
    (hc : check e p = true) {s : Point} (hs : Within b s) : 0 ≤ g s := by
  refine box_extend hb hg ?_ hs
  intro t ht
  exact nonneg_of_mul_nonneg_left ((h t ht).nonneg ht hc) (pow_pos (den_pos hb ht) _)

/-- u/v is a nonnegative multiplier of the clipping plane. v=0 proves
the cell disjoint by a strict estimate. -/
def clip (e : Cfg) (b : Box) (p q : P) (n u v : ℕ) : Bool :=
  if v == 0 then check e (-q * nat (b.1.n*b.2.1.n*b.2.2.n) - pden e b)
  else if u == 0 then check e p
  else check e (nat v * p - nat u * q * (pden e b)^n)

theorem clip_sound {g f : Point → ℝ} {n u v : ℕ}
    (hp : Represents e b p (n+1) g) (hq : Represents e b q 1 f)
    (hg : Continuous g) (hf : Continuous f) (hb : Valid b)
    (hc : clip e b p q n u v = true) {s : Point}
    (hs : Within b s) (hsf : 0 ≤ f s) : 0 ≤ g s := by
  unfold clip at hc
  split at hc
  · let a := b.1.n*b.2.1.n*b.2.2.n
    have h : Represents e b (-q * nat a - pden e b) 1 (fun x => -f x*a-1) := by
      intro t ht
      apply (((hq t ht).neg.mul (rep_nat _)).sub (rep_den e t b)).congr
      ring
    have hh := h.sound (by fun_prop) hb hc hs
    have hnon := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsf) (Nat.cast_nonneg (α:=ℝ) a)
    linarith
  · rename_i hv
    split at hc
    · exact hp.sound hg hb hc hs
    · have h : Represents e b (nat v * p - nat u * q * (pden e b)^n) (n+1)
          (fun x => v * g x - u * f x) := by
        intro t ht
        apply (((rep_nat _).mul (hp t ht)).sub
          (((rep_nat _).mul (hq t ht)).mul ((rep_den e t b).pow n))).congr
        rw [pow_succ]; ring
      have hh := h.sound (by fun_prop) hb hc hs
      have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt beq_iff_eq.mpr hv))
      exact nonneg_of_mul_nonneg_right
        ((mul_nonneg (Nat.cast_nonneg u) hsf).trans (sub_nonneg.mp hh)) hv'

end LJ.Pack
