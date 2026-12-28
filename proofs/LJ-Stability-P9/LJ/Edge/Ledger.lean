import LJ.Edge.Panel
import LJ.Edge.Price
import LJ.Triangle

/-! A charged cell has two independent obligations. Compare a polynomial
with zero, and cover its correction using pointwise edge prices. -/
namespace LJ.Edge
open LJ.Tri LJ.Pack Tensor

def tested (M : Mesh) (r : Index) (e : Cfg) (b : Box) (u v : ℕ) (vs : Bill) : Bool :=
  if r.2.2 = M.size then outerTest (M.outside r.1 r.2.1) e b u v vs
  else innerTest (M.inside r.1 r.2.1 r.2.2) e b u v vs

noncomputable def cycle (U : Budget) (x y z : ℝ) :=
  U.side x y z + U.side y z x + U.side z x y

def Positive (U : Budget) := ∀ x y z, 0 ≤ U.side x y z

noncomputable def third (M : Mesh) (r : Index) (s : Point) : ℝ :=
  if r.2.2 = M.size then (M.outside r.1 r.2.1).third s
  else (M.band r.2.2).sq s.2.2

structure Actual (M : Mesh) (r : Index) (s : Point) (x y z : ℝ) : Prop where
  first : (M.band r.1).sq s.1 = radius x ^ 2
  second : (M.band r.2.1).sq s.2.1 = radius y ^ 2
  last : third M r s = radius z ^ 2

def Funded (M : Mesh) (U : Budget) (r : Index) (b : Box) (vs : Bill) : Prop :=
  Valid b → ∀ s, Within b s → ∀ x y z, Actual M r s x y z →
    100 * total (localPt b s) vs ≤ cycle U x y z

inductive Paid (M : Mesh) (U : Budget) (r : Index) : Box → Prop
  | free {e b u v} (ok : M.job r e b u v = true) : Paid M U r b
  | charge {e b u v vs} (ok : tested M r e b u v vs = true)
      (funds : Funded M U r b vs) : Paid M U r b
  | split {b : Box} (i : ℕ)
      (l : Paid M U r (chop b i Cell.left)) (h : Paid M U r (chop b i Cell.right)) :
      Paid M U r b

def All (M : Mesh) (U : Budget) := ∀ r ∈ Mesh.rows M.size, Paid M U r cube

variable {M : Mesh} {U : Budget} {r : Index} {b : Box} {s : Point} {x y z : ℝ}

theorem Positive.cycle (h : Positive U) (x y z : ℝ) : 0 ≤ Edge.cycle U x y z :=
  add_nonneg (add_nonneg (h _ _ _) (h _ _ _)) (h _ _ _)

theorem All.get (h : All M U) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hj : j < M.size) (hk : k ≤ M.size) : Paid M U (i,j,k) cube := by
  apply h
  unfold Mesh.rows
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨j,?_,
    List.mem_map.mpr ⟨k,?_,rfl⟩⟩⟩
  · exact List.mem_range'.mpr ⟨j-i,by omega,by omega⟩
  · exact List.mem_range'.mpr ⟨k-j,by omega,by omega⟩

def Works (M : Mesh) (r : Index) (s : Point) (c : ℝ) : Prop :=
  let m := M.n + 1
  let f : ℝ := 2^(2*(2*m+1))
  if r.2.2 = M.size then
    let O := M.outside r.1 r.2.1
    0 < O.D → 0 ≤ O.cut s → 0 ≤ O.cost s + f * (O.D:ℝ)^(2*m+1) * (outside O s)^m * c
  else
    let I := M.inside r.1 r.2.1 r.2.2
    0 ≤ I.cut s → 0 ≤ I.cost s + f * (inside I s)^m * c

theorem Works.mono {c d : ℝ} (h : Works M r s c) (ha : Actual M r s x y z) (hd : c ≤ d) :
    Works M r s d := by
  unfold Works at *
  dsimp only at h ⊢
  split at h <;> rename_i he
  · rw [if_pos he]
    intro hk hf
    refine (h hk hf).trans (add_le_add_left (mul_le_mul_of_nonneg_left hd ?_) _)
    simp only [outside,Mesh.outside,ha.first,ha.second]
    positivity
  · rw [if_neg he]
    intro hf
    refine (h hf).trans (add_le_add_left (mul_le_mul_of_nonneg_left hd ?_) _)
    have hz := ha.last
    rw [third,if_neg he] at hz
    simp only [inside,Mesh.inside,ha.first,ha.second,hz]
    positivity

theorem free_sound {e : Cfg} {u v : ℕ} (ht : M.job r e b u v = true) (hb : Valid b)
    (hs : Within b s) : Works M r s 0 := by
  unfold Works
  dsimp only
  unfold Mesh.job at ht
  split at ht <;> rename_i he
  · rw [if_pos he]
    intro hD hf
    rw [mul_zero,add_zero]
    let O := M.outside r.1 r.2.1
    refine clip_sound (g := O.cost) (f := O.cut) ?_ ?_ ?_ ?_ hb ht hs hf
    · intro t ht
      exact O.rep_body hD (rep_bar hb.1 rep_X ht.1 O.i) (rep_bar hb.2.1 rep_Y ht.2.1 O.j)
        (rep_Z.hi hb.2.2 ht.2.2) (rep_Z.d _)
    · intro t ht
      rw [pow_one]
      apply ((O.rep_face (rep_bar hb.1 rep_X ht.1 O.i)
        (rep_bar hb.2.1 rep_Y ht.2.1 O.j) (b.2.2.atVal t.2.2)).mul (rep_Z.d b.2.2)).congr
      unfold mapPt den
      ring
    · unfold Outer.cost Outer.third Outer.cut plane; fun_prop
    · unfold Outer.cut plane; fun_prop
  · rw [if_neg he]
    intro hf
    rw [mul_zero,add_zero]
    let I := M.inside r.1 r.2.1 r.2.2
    refine clip_sound (g := I.cost) (f := I.cut) ?_ ?_ ?_ ?_ hb ht hs hf
    · intro t ht
      exact I.rep_body (rep_bar hb.1 rep_X ht.1 I.i) (rep_bar hb.2.1 rep_Y ht.2.1 I.j)
        (rep_bar hb.2.2 rep_Z ht.2.2 I.k)
    · intro t ht
      rw [pow_one]
      have hw := rep_bar hb.2.2 (rep_Z (e := e) (t := t)) ht.2.2 I.k
      exact rep_plane (rep_bar hb.1 rep_X ht.1 I.i) (rep_bar hb.2.1 rep_Y ht.2.1 I.j) hw.num hw.den
    · unfold Inner.cost Tri.corner; fun_prop
    · unfold Inner.cut plane; fun_prop

theorem paid_sound {e : Cfg} {u v : ℕ} {vs : Bill} (ht : tested M r e b u v vs = true)
    (hb : Valid b) (hs : Within b s) : Works M r s (100*total (localPt b s) vs) := by
  unfold Works
  dsimp only
  unfold tested at ht
  split at ht <;> rename_i he
  · rw [if_pos he]
    intro hd hf
    apply (outer_sound _ hd u v vs hb ht hs hf).trans_eq
    unfold inc outScale Tensor.scale
    push_cast
    simp only [Mesh.outside]
    ring
  · rw [if_neg he]
    intro hf
    apply (inner_sound _ u v vs hb ht hs hf).trans_eq
    unfold inc Tensor.scale
    push_cast
    simp only [Mesh.inside]
    ring

theorem Paid.sound (h : Paid M U r b) (hp : Positive U) (hb : Valid b) (hs : Within b s)
    (ha : Actual M r s x y z) : Works M r s (cycle U x y z) := by
  induction h with
  | free ok => exact (free_sound ok hb hs).mono ha (hp.cycle _ _ _)
  | charge ok funds => exact (paid_sound ok hb hs).mono ha (funds hb s hs x y z ha)
  | split i _ _ ihl ihr =>
    rcases chop_covers hb i hs with hl|hr
    · exact ihl (chop_valid hb i).1 hl
    · exact ihr (chop_valid hb i).2 hr

end LJ.Edge
