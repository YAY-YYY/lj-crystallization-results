import LJ.Edge.Tensor

/-! Adding an interpolated edge payment to a triangle polynomial. -/
namespace LJ.Edge.Tensor
open LJ.Pack LJ.Tri

def extra (e : Cfg) (b : Box) (m a n : ℕ) (f : Pack.P) (vs : Bill) :=
  nat (a*size b^2) * pack e vs * f^m * pden e b ^ n

noncomputable def inc (b : Box) (m a : ℕ) (g : Point → ℝ) (vs : Bill) (s : Point) :=
  (a:ℝ) * total (localPt b s) vs * (g s)^m

variable {e : Cfg} {b : Box}

theorem extra_rep {m a n u : ℕ} {f : Pack.P} {g : Point → ℝ}
    (hb : Valid b) (hf : Represents e b f 1 g)
    (vs : Bill) (hu : 2+m+n = u) :
    Represents e b (extra e b m a n f vs) u (inc b m a g vs) := by
  intro t ht
  have h := hf t ht
  rw [pow_one] at h
  apply ((((rep_nat _).mul (rep_raw vs hb ht)).mul (h.pow m)).mul ((rep_den e t b).pow n)).congr
  rw [← hu, pow_add, pow_add, mul_pow]
  unfold inc
  push_cast
  have he : den b t = normalizer t * size b := by
    unfold den normalizer size Cell.den
    push_cast
    ring
  rw [show den b t ^ 2 = normalizer t ^ 2 * (size b:ℝ)^2 by rw [he,mul_pow]]
  ring

theorem cont_inc (b : Box) (m a : ℕ) {g : Point → ℝ} (vs : Bill) (hg : Continuous g) :
    Continuous (inc b m a g vs) :=
  (continuous_const.mul (continuous_total b vs)).mul (hg.pow _)

def scale (m : ℕ) := 100 * 2^(2*(2*m+1))

def innerTest (I : Inner) (e : Cfg) (b : Box) (u v : ℕ) (vs : Bill) :=
  let x := bar b.1 (X e) I.i
  let y := bar b.2.1 (Y e) I.j
  let z := bar b.2.2 (Z e) I.k
  let corr := extra e b (I.n+1) (scale (I.n+1)) (2*I.n+1) (x.x*y.x*z.x) vs
  clip e b (I.body x y z + corr) (pplane I.i I.j x y z.x z.d) (3*(I.n+1)) u v

noncomputable def inside (I : Inner) (s : Point) :=
  I.i.sq s.1 * I.j.sq s.2.1 * I.k.sq s.2.2

theorem inner_sound (I : Inner) (u v : ℕ) (vs : Bill) (hb : Valid b)
    (hc : innerTest I e b u v vs = true) {s : Point} (hs : Within b s)
    (hf : 0 ≤ I.cut s) : 0 ≤ I.cost s + inc b (I.n+1) (scale (I.n+1)) (inside I) vs s := by
  have hx (t : Point) (ht : pointOK t) := rep_bar hb.1 (rep_X (e:=e) (t:=t)) ht.1 I.i
  have hy (t : Point) (ht : pointOK t) := rep_bar hb.2.1 (rep_Y (e:=e) (t:=t)) ht.2.1 I.j
  have hz (t : Point) (ht : pointOK t) := rep_bar hb.2.2 (rep_Z (e:=e) (t:=t)) ht.2.2 I.k
  have hr : Represents e b
      ((bar b.1 (X e) I.i).x * (bar b.2.1 (Y e) I.j).x * (bar b.2.2 (Z e) I.k).x) 1
      (inside I) := by
    intro t ht
    apply ((((hx t ht).num).mul (hy t ht).num).mul (hz t ht).num).congr
    unfold inside mapPt den
    ring
  refine clip_sound (g := fun s => I.cost s + inc b (I.n+1) (scale (I.n+1)) (inside I) vs s)
    (f := I.cut) ?_ ?_ ?_ ?_ hb hc hs hf
  · intro t ht
    have h := extra_rep (m:=I.n+1) (a:=scale (I.n+1)) (n:=2*I.n+1)
      (u:=3*(I.n+1)+1) hb hr vs (by omega) t ht
    rw [add_mul]
    exact (I.rep_body (hx t ht) (hy t ht) (hz t ht)).add h
  · intro t ht
    rw [pow_one]
    exact rep_plane (hx t ht) (hy t ht) (hz t ht).num (hz t ht).den
  · exact Continuous.add (by unfold Inner.cost Tri.corner; fun_prop)
      (cont_inc b _ _ vs (by unfold inside Band.sq; fun_prop))
  · unfold Inner.cut plane; fun_prop

def outScale (O : Outer) := scale O.m * O.D^(2*O.m+1)
def outerTest (O : Outer) (e : Cfg) (b : Box) (u v : ℕ) (vs : Bill) :=
  let x := bar b.1 (X e) O.i
  let y := bar b.2.1 (Y e) O.j
  let z := b.2.2
  let corr := extra e b O.m (outScale O) O.m (x.x*y.x*z.d (Z e)) vs
  clip e b (O.body x y (z.hi (Z e)) (z.d (Z e)) + corr) (O.face x y * z.d (Z e))
    (2*O.m+1) u v

noncomputable def outside (O : Outer) (s : Point) := O.i.sq s.1 * O.j.sq s.2.1

theorem outer_sound (O : Outer) (hD : 0 < O.D) (u v : ℕ) (vs : Bill) (hb : Valid b)
    (hc : outerTest O e b u v vs = true) {s : Point} (hs : Within b s)
    (hf : 0 ≤ O.cut s) : 0 ≤ O.cost s + inc b O.m (outScale O) (outside O) vs s := by
  have hx (t : Point) (ht : pointOK t) := rep_bar hb.1 (rep_X (e:=e) (t:=t)) ht.1 O.i
  have hy (t : Point) (ht : pointOK t) := rep_bar hb.2.1 (rep_Y (e:=e) (t:=t)) ht.2.1 O.j
  have hz (t : Point) := (rep_Z (e:=e) (t:=t)).d b.2.2
  have hr : Represents e b
      ((bar b.1 (X e) O.i).x * (bar b.2.1 (Y e) O.j).x * b.2.2.d (Z e)) 1
      (outside O) := by
    intro t ht
    apply ((((hx t ht).num).mul (hy t ht).num).mul (hz t)).congr
    unfold outside mapPt den
    ring
  refine clip_sound (g := fun s => O.cost s + inc b O.m (outScale O) (outside O) vs s)
    (f := O.cut) ?_ ?_ ?_ ?_ hb hc hs hf
  · intro t ht
    have h := extra_rep (m:=O.m) (a:=outScale O) (n:=O.m)
      (u:=2*O.m+1+1) hb hr vs (by omega) t ht
    rw [add_mul]
    exact (O.rep_body hD (hx t ht) (hy t ht) (rep_Z.hi hb.2.2 ht.2.2) (hz t)).add h
  · intro t ht
    rw [pow_one]
    apply ((O.rep_face (hx t ht) (hy t ht) (b.2.2.atVal t.2.2)).mul (hz t)).congr
    unfold den mapPt
    ring
  · exact Continuous.add (by unfold Outer.cost Outer.third Outer.cut plane; fun_prop)
      (cont_inc b _ _ vs (by unfold outside Band.sq; fun_prop))
  · unfold Outer.cut plane; fun_prop

end LJ.Edge.Tensor
