import LJ.Q.Exterior
import LJ.Edge.Panel

namespace LJ.Q
open LJ.Pack LJ.Tri LJ.Edge.Tensor

variable {e : Cfg} {b : Box}

def testI (I : Interior) (e : Cfg) (b : Box) (u v : ℕ) (vs : Bill) :=
  let x := bar b.1 (X e) I.raw.i
  let y := bar b.2.1 (Y e) I.raw.j
  let z := bar b.2.2 (Z e) I.raw.k
  let corr := extra e b (I.raw.n+1) (scale (I.raw.n+1)) (2*I.raw.n+1) (x.x*y.x*z.x) vs
  clip e b (I.body x y z + corr) (pplane I.raw.i I.raw.j x y z.x z.d) (3*(I.raw.n+1)) u v

theorem soundI (I : Interior) (hn : 0 < I.raw.n) (u v : ℕ) (vs : Bill) (hb : Valid b)
    (hc : testI I e b u v vs = true) {s : Point} (hs : Within b s)
    (hf : 0 ≤ I.raw.cut s) : 0 ≤ I.cost s + inc b (I.raw.n+1) (scale (I.raw.n+1)) (inside I.raw) vs s := by
  have hx (t : Point) (ht : pointOK t) := rep_bar hb.1 (rep_X (e:=e) (t:=t)) ht.1 I.raw.i
  have hy (t : Point) (ht : pointOK t) := rep_bar hb.2.1 (rep_Y (e:=e) (t:=t)) ht.2.1 I.raw.j
  have hz (t : Point) (ht : pointOK t) := rep_bar hb.2.2 (rep_Z (e:=e) (t:=t)) ht.2.2 I.raw.k
  have hr : Represents e b
      ((bar b.1 (X e) I.raw.i).x * (bar b.2.1 (Y e) I.raw.j).x * (bar b.2.2 (Z e) I.raw.k).x) 1
      (inside I.raw) := by
    intro t ht
    apply ((((hx t ht).num).mul (hy t ht).num).mul (hz t ht).num).congr
    unfold inside mapPt den
    ring
  refine clip_sound (g := fun s => I.cost s + inc b (I.raw.n+1) (scale (I.raw.n+1)) (inside I.raw) vs s)
    (f := I.raw.cut) ?_ ?_ ?_ ?_ hb hc hs hf
  · intro t ht
    have h := extra_rep (m:=I.raw.n+1) (a:=scale (I.raw.n+1)) (n:=2*I.raw.n+1)
      (u:=3*(I.raw.n+1)+1) hb hr vs (by omega) t ht
    rw [add_mul]
    exact (I.rep_body hn (hx t ht) (hy t ht) (hz t ht)).add h
  · intro t ht
    rw [pow_one]
    exact rep_plane (hx t ht) (hy t ht) (hz t ht).num (hz t ht).den
  · exact Continuous.add (by unfold Interior.cost angleTerm; fun_prop)
      (cont_inc b _ _ vs (by unfold inside Band.sq; fun_prop))
  · unfold Inner.cut plane; fun_prop

def testO (O : Exterior) (e : Cfg) (b : Box) (u v : ℕ) (vs : Bill) :=
  let x := bar b.1 (X e) O.raw.i
  let y := bar b.2.1 (Y e) O.raw.j
  let z := b.2.2
  let corr := extra e b O.raw.m (outScale O.raw) (O.raw.m+1) (x.x*y.x*z.d (Z e)) vs
  clip e b (O.body x y (z.hi (Z e)) (z.d (Z e)) + corr) (O.raw.face x y * z.d (Z e))
    (2*O.raw.m+1+1) u v

theorem soundO (O : Exterior) (hD : 0 < O.raw.D) (u v : ℕ) (vs : Bill) (hb : Valid b)
    (hc : testO O e b u v vs = true) {s : Point} (hs : Within b s)
    (hf : 0 ≤ O.raw.cut s) : 0 ≤ O.cost s + inc b O.raw.m (outScale O.raw) (outside O.raw) vs s := by
  have hx (t : Point) (ht : pointOK t) := rep_bar hb.1 (rep_X (e:=e) (t:=t)) ht.1 O.raw.i
  have hy (t : Point) (ht : pointOK t) := rep_bar hb.2.1 (rep_Y (e:=e) (t:=t)) ht.2.1 O.raw.j
  have hz (t : Point) := (rep_Z (e:=e) (t:=t)).d b.2.2
  have hr : Represents e b
      ((bar b.1 (X e) O.raw.i).x * (bar b.2.1 (Y e) O.raw.j).x * b.2.2.d (Z e)) 1
      (outside O.raw) := by
    intro t ht
    apply ((((hx t ht).num).mul (hy t ht).num).mul (hz t)).congr
    unfold outside mapPt den
    ring
  refine clip_sound (g := fun s => O.cost s + inc b O.raw.m (outScale O.raw) (outside O.raw) vs s)
    (f := O.raw.cut) ?_ ?_ ?_ ?_ hb hc hs hf
  · intro t ht
    have h := extra_rep (m:=O.raw.m) (a:=outScale O.raw) (n:=O.raw.m+1)
      (u:=2*O.raw.m+1+1+1) hb hr vs (by omega) t ht
    rw [add_mul]
    exact (O.rep_body hD (hx t ht) (hy t ht) (rep_Z.hi hb.2.2 ht.2.2) (hz t)).add h
  · intro t ht
    rw [pow_one]
    apply ((O.raw.rep_face (hx t ht) (hy t ht) (b.2.2.atVal t.2.2)).mul (hz t)).congr
    unfold den mapPt
    ring
  · exact Continuous.add (by unfold Exterior.cost Outer.third Outer.cut plane; fun_prop)
      (cont_inc b _ _ vs (by unfold outside Band.sq; fun_prop))
  · unfold Outer.cut plane; fun_prop

end LJ.Q
