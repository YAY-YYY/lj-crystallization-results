import LJ.Outer

namespace LJ.Tri
open LJ.Pack

/-- Knot radii in units of 1/1000. Each node pair gives a list of integer
coefficients in ascending powers of the squared-length difference. -/
structure Mesh where
  n : ℕ
  size : ℕ
  knots : List ℕ
  coeffs : List (List (List ℤ))

namespace Mesh
variable (M : Mesh)
def node (i : ℕ) := M.knots.getD i 0
def band (i : ℕ) : Band := ⟨M.node i,M.node (i+1)⟩
def coeff (i j k : ℕ) := (((M.coeffs.getD i []).getD j []).getD k 0)
def table (i j : ℕ) : Table := fun k => corners (fun x y => M.coeff x y k) i j
def inside (i j k : ℕ) : Inner :=
  ⟨M.n,M.band i,M.band j,M.band k,M.table i j,M.table i k,M.table j k⟩
def outside (i j : ℕ) : Outer :=
  ⟨M.n+1,M.band i,M.band j,M.node M.size,M.table i j⟩

def job (r : Index) (e : Cfg) : Box → ℕ → ℕ → Bool :=
  if r.2.2 = M.size then (M.outside r.1 r.2.1).test e
  else (M.inside r.1 r.2.1 r.2.2).test e

def Part (r : Index) (e : Cfg) (b : Box) : Prop := ∃ T, verify (M.job r e) b T = true
def Good (r : Index) : Prop := ∃ e, M.Part r e cube

theorem leaf (r : Index) (e : Cfg) (b : Box) (u v : ℕ)
    (hc : M.job r e b u v = true) : M.Part r e b := ⟨.leaf u v,hc⟩

theorem branch {r : Index} {e : Cfg} {b : Box} (i : ℕ)
    (hl : M.Part r e (chop b i Cell.left))
    (hr : M.Part r e (chop b i Cell.right)) : M.Part r e b := by
  obtain ⟨L,hL⟩ := hl
  obtain ⟨R,hR⟩ := hr
  exact ⟨.split i L R,by rw [verify,hL,hR];rfl⟩

def rows (n : ℕ) : List Index :=
  (List.range n).flatMap fun i => (List.range' i (n-i)).flatMap fun j =>
    (List.range' j (n+1-j)).map fun k => (i,j,k)

def All : Prop := ∀ r ∈ rows M.size, M.Good r

theorem get {M : Mesh} (h : M.All) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hj : j < M.size) (hk : k ≤ M.size) : M.Good (i,j,k) := by
  apply h
  unfold rows
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨j,?_,
    List.mem_map.mpr ⟨k,?_,rfl⟩⟩⟩
  · exact List.mem_range'.mpr ⟨j-i,by omega,by omega⟩
  · exact List.mem_range'.mpr ⟨k-j,by omega,by omega⟩

theorem inside_ok {M : Mesh} (h : M.All) {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) (hk : k < M.size) (s : Point) (hs : Within cube s)
    (hf : 0 ≤ (M.inside i j k).cut s) : 0 ≤ (M.inside i j k).cost s := by
  obtain ⟨e,T,ht⟩ := get h hij hjk (hjk.trans_lt hk) hk.le
  simp only [job,if_neg hk.ne] at ht
  exact (M.inside i j k).sound e T ht s hs hf

theorem outside_ok {M : Mesh} (h : M.All) {i j : ℕ} (hij : i ≤ j)
    (hj : j < M.size) (hd : 0 < (M.outside i j).D) (s : Point) (hs : Within cube s)
    (hf : 0 ≤ (M.outside i j).cut s) : 0 ≤ (M.outside i j).cost s := by
  obtain ⟨e,T,ht⟩ := get h hij hj.le hj le_rfl
  simp only [job,if_pos rfl] at ht
  exact (M.outside i j).sound hd e T ht s hs hf

end Mesh
end LJ.Tri
