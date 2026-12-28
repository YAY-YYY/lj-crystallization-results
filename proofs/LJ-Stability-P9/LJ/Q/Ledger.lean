import LJ.Q.Panel
import LJ.Edge.Ledger

/-! The existing payment ledger depends only on the radii. Its supports
therefore transfer unchanged to the quadratic angular test. -/
namespace LJ.Q
open LJ.Tri LJ.Pack LJ.Edge LJ.Edge.Tensor

def admits (M : Mesh) (r : Index) (e : Cfg) (b : Box) (u v : ℕ) (vs : Bill) : Bool :=
  if r.2.2 = M.size then testO (outer M r.1 r.2.1) e b u v vs
  else testI (inner M r.1 r.2.1 r.2.2) e b u v vs

inductive Covered (M : Mesh) (U : Budget) (r : Index) : Box → Prop
  | free {e b u v} (ok : admits M r e b u v [] = true) : Covered M U r b
  | charge {e b u v vs} (ok : admits M r e b u v vs = true)
      (funds : Funded M U r b vs) : Covered M U r b
  | split {b : Box} (i : ℕ)
      (l : Covered M U r (chop b i Cell.left)) (h : Covered M U r (chop b i Cell.right)) :
      Covered M U r b

def Complete (M : Mesh) (U : Budget) := ∀ r ∈ Mesh.rows M.size, Covered M U r cube

variable {M : Mesh} {U : Budget} {r : Index} {b : Box} {s : Point} {x y z : ℝ}

theorem Complete.get (h : Complete M U) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hj : j < M.size) (hk : k ≤ M.size) : Covered M U (i,j,k) cube := by
  apply h
  unfold Mesh.rows
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨j,?_,
    List.mem_map.mpr ⟨k,?_,rfl⟩⟩⟩
  · exact List.mem_range'.mpr ⟨j-i,by omega,by omega⟩
  · exact List.mem_range'.mpr ⟨k-j,by omega,by omega⟩

def Supported (M : Mesh) (r : Index) (s : Point) (c : ℝ) : Prop :=
  let m := M.n + 1
  let f : ℝ := 2^(2*(2*m+1))
  if r.2.2 = M.size then
    let O := outer M r.1 r.2.1
    0 < O.raw.D → 0 ≤ O.raw.cut s → 0 ≤ O.cost s + f * (O.raw.D:ℝ)^(2*m+1) * (outside O.raw s)^m * c
  else
    let I := inner M r.1 r.2.1 r.2.2
    0 ≤ I.raw.cut s → 0 ≤ I.cost s + f * (inside I.raw s)^m * c

theorem Supported.mono {c d : ℝ} (h : Supported M r s c) (ha : Actual M r s x y z) (hd : c ≤ d) :
    Supported M r s d := by
  unfold Supported at *
  dsimp only at h ⊢
  split at h <;> rename_i he
  · rw [if_pos he]
    intro hk hf
    refine (h hk hf).trans (add_le_add_left (mul_le_mul_of_nonneg_left hd ?_) _)
    simp only [outside,outer,Mesh.outside,ha.first,ha.second]
    positivity
  · rw [if_neg he]
    intro hf
    refine (h hf).trans (add_le_add_left (mul_le_mul_of_nonneg_left hd ?_) _)
    have hz := ha.last
    rw [third,if_neg he] at hz
    simp only [inside,inner,Mesh.inside,ha.first,ha.second,hz]
    positivity

theorem patch_sound (hn : 0 < M.n) {e : Cfg} {u v : ℕ} {vs : Bill} (ht : admits M r e b u v vs = true)
    (hb : Valid b) (hs : Within b s) : Supported M r s (100*total (localPt b s) vs) := by
  unfold Supported
  dsimp only
  unfold admits at ht
  split at ht <;> rename_i he
  · rw [if_pos he]
    intro hd hf
    apply (soundO _ hd u v vs hb ht hs hf).trans_eq
    unfold inc outScale Tensor.scale
    push_cast
    simp only [outer,Mesh.outside]
    ring
  · rw [if_neg he]
    intro hf
    apply (soundI _ hn u v vs hb ht hs hf).trans_eq
    unfold inc Tensor.scale
    push_cast
    simp only [inner,Mesh.inside]
    ring

theorem Covered.sound (hn : 0 < M.n) (h : Covered M U r b) (hp : Positive U) (hb : Valid b) (hs : Within b s)
    (ha : Actual M r s x y z) : Supported M r s (cycle U x y z) := by
  induction h with
  | free ok => 
    have hz := patch_sound hn ok hb hs
    simp only [total, mul_zero] at hz
    exact hz.mono ha (hp.cycle _ _ _)
  | charge ok funds => exact (patch_sound hn ok hb hs).mono ha (funds hb s hs x y z ha)
  | split i _ _ ihl ihr =>
    rcases chop_covers hb i hs with hl|hr
    · exact ihl (chop_valid hb i).1 hl
    · exact ihr (chop_valid hb i).2 hr

end LJ.Q
