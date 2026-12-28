import LJ.Mesh

/-! Tensor products of trilinear interpolants on a closed dyadic box.
Each factor is specified by its eight integer corner values. -/
namespace LJ.Edge.Tensor
open LJ.Pack

abbrev Key := Bool × Bool × Bool

structure V8 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
deriving DecidableEq

def V8.get (v : V8) (i : Key) : ℤ :=
  if i.1 then if i.2.1 then if i.2.2 then v.h else v.g
    else if i.2.2 then v.f else v.e
  else if i.2.1 then if i.2.2 then v.d else v.c
    else if i.2.2 then v.b else v.a

noncomputable def lerp (x a b : ℝ) := (1-x)*a+x*b
noncomputable def blend (t : Point) (v : Key → ℝ) :=
  lerp t.1 (lerp t.2.1 (lerp t.2.2 (v (false,false,false)) (v (false,false,true)))
                        (lerp t.2.2 (v (false,true,false)) (v (false,true,true))))
           (lerp t.2.1 (lerp t.2.2 (v (true,false,false)) (v (true,false,true)))
                        (lerp t.2.2 (v (true,true,false)) (v (true,true,true))))

noncomputable def V8.ev (v : V8) (t : Point) := blend t fun i => (v.get i:ℝ)

noncomputable def rel (b : Cell) (s : ℝ) : ℝ := b.n*s - b.k
noncomputable def localPt (b : Box) (s : Point) : Point :=
  (rel b.1 s.1, rel b.2.1 s.2.1, rel b.2.2 s.2.2)
def size (b : Box) := b.1.n*b.2.1.n*b.2.2.n

theorem rel_map {b : Cell} (hb : b.lt) {x : ℝ} (hx : 0 ≤ x) :
    rel b (b.atVal x) = x/(1+x) := by
  have hn := hb.pos
  have hp : 0 < 1+x := by linarith
  unfold rel Cell.atVal Cell.den
  field_simp
  ring

theorem rel_within {b : Cell} (hb : b.lt) {s : ℝ} (hs : s ∈ b.domain) :
    rel b s ∈ Set.Icc (0:ℝ) 1 := by
  have a := (div_le_iff₀' hb.pos).mp hs.1
  have d := (le_div_iff₀' hb.pos).mp hs.2
  unfold rel
  exact ⟨by linarith,by linarith⟩

def V8.pack (v : V8) (e : Cfg) : Pack.P :=
  ((int v.a + int v.b * Z e) + (int v.c + int v.d * Z e)*Y e) +
  ((int v.e + int v.f * Z e) + (int v.g + int v.h * Z e)*Y e)*X e

variable {e : Cfg} {t : Point} {b : Box}

theorem rep_lerp {x a d u : ℝ} {p q r : Pack.P} (hx : Rep e t p x)
    (h0 : 0 ≤ x) (ha : Rep e t q (a*u)) (hd : Rep e t r (d*u)) :
    Rep e t (q+r*p) (lerp (x/(1+x)) a d * (u*(1+x))) := by
  have hh : 0 < 1+x := by linarith
  apply (ha.add (hd.mul hx)).congr
  unfold lerp
  field_simp
  ring

theorem rep_pair {x : ℝ} {p : Pack.P} (hx : Rep e t p x) (h0 : 0 ≤ x) (a d : ℤ) :
    Rep e t (int a+int d*p) (lerp (x/(1+x)) a d * (1+x)) := by
  have hh : 0 < 1+x := by linarith
  apply ((rep_int a).add ((rep_int d).mul hx)).congr
  unfold lerp
  field_simp
  ring

noncomputable def normalizer (t : Point) := ((1+t.2.2)*(1+t.2.1))*(1+t.1)

theorem V8.rep (v : V8) (hb : Valid b) (ht : pointOK t) :
    Rep e t (v.pack e) (v.ev (localPt b (mapPt b t)) * normalizer t) := by
  apply (rep_lerp rep_X ht.1
    (rep_lerp rep_Y ht.2.1 (rep_pair rep_Z ht.2.2 v.a v.b) (rep_pair rep_Z ht.2.2 v.c v.d))
    (rep_lerp rep_Y ht.2.1 (rep_pair rep_Z ht.2.2 v.e v.f) (rep_pair rep_Z ht.2.2 v.g v.h))).congr
  unfold ev localPt mapPt
  simp only [rel_map hb.1 ht.1,rel_map hb.2.1 ht.2.1,rel_map hb.2.2 ht.2.2]
  rfl

structure Deal where
  weight : V8
  arc : V8
deriving DecidableEq

abbrev Bill := List Deal

def pack (e : Cfg) : Bill → Pack.P
  | [] => 0
  | v::vs => v.weight.pack e * v.arc.pack e + pack e vs

noncomputable def total (t : Point) : Bill → ℝ
  | [] => 0
  | v::vs => v.weight.ev t * v.arc.ev t + total t vs

theorem rep_raw (vs : Bill) (hb : Valid b) (ht : pointOK t) :
    Rep e t (pack e vs) (total (localPt b (mapPt b t)) vs * normalizer t ^ 2) := by
  induction vs with
  | nil =>
    simp only [pack,total,zero_mul]
    exact rep_zero
  | cons v vs ih =>
    have hw := v.weight.rep (e := e) hb ht
    have hv := v.arc.rep (e := e) hb ht

    rw [pack,total]
    apply ((hw.mul hv).add ih).congr
    ring

theorem rep_total (vs : Bill) (hb : Valid b) (ht : pointOK t) :
    Rep e t (pack e vs * nat (size b)^2) (total (localPt b (mapPt b t)) vs * den b t ^ 2) := by
  apply ((rep_raw vs hb ht).mul ((rep_nat _).pow 2)).congr
  unfold normalizer den Cell.den size
  push_cast
  ring

theorem continuous_total (b : Box) (vs : Bill) : Continuous (fun s => total (localPt b s) vs) := by
  induction vs with
  | nil => simp [total, continuous_const]
  | cons v vs ih =>
    simp only [total]
    refine Continuous.add ?_ ih
    unfold V8.ev blend lerp localPt rel
    fun_prop

end LJ.Edge.Tensor
