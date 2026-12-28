import LJ.Axis

namespace LJ.Tri.Axis
open LJ.IP LJ.Pack LJ.Stability

variable (W : Axis) (A : Data)

def panelCheck (e : Cfg) (i : ℕ) (cuts : List ℕ) :=
  Uni.cover e (W.payment A i) W.S (some ((A.grid.band i).b^2)) ((A.grid.band i).a^2) cuts

def rayCheck (e : Cfg) (cuts : List ℕ) :=
  Uni.cover e W.rem W.S none (A.grid.node A.grid.size ^ 2) cuts

def total : ℤ := atZero W.p 0 + W.H*A.gram 0 A.refIndex A.refIndex
noncomputable def value : ℝ := W.total A / (2*(W.L:ℝ))

structure Certified : Prop extends W.Ready where
  spec : ∀ t, 0 ≤ t → 0 ≤ ev W.p t
  rays : W.TailOK A
  cells : ∀ i, i < A.grid.size → W.CellOK A i

variable {W A}

theorem Ready.cell_checked (h : W.Ready) (e : Cfg) (i : ℕ) (cuts : List ℕ)
    (hc : W.panelCheck A e i cuts = true) : W.CellOK A i := by
  intro x hl hu
  apply Uni.cover_sound h.S_pos hc x
  · simpa using hl
  · rintro b hb
    cases hb
    simpa using hu

theorem Ready.ray_checked (h : W.Ready) (e : Cfg) (cuts : List ℕ)
    (hc : W.rayCheck A e cuts = true) : W.TailOK A := by
  intro x hl
  exact Uni.cover_sound h.S_pos hc x (by simpa using hl) (by simp)

theorem spec_checked (e : Cfg) (d : ℕ) (cuts : List ℕ) (hd : 0 < d)
    (hc : Uni.cover e W.p d none 0 cuts = true) : ∀ x, 0 ≤ x → 0 ≤ ev W.p x :=
  fun x hx => Uni.cover_sound hd hc x (by simpa using hx) (by simp)

theorem Ready.val_lt (h : W.Ready) {u v : ℕ} (hv : 0 < v)
    (hc : W.total A * v < 2 * W.L * (u:ℤ)) : W.value A < (u:ℝ)/v := by
  have hL : (0:ℝ) < W.L := Int.cast_pos.mpr h.hL
  rw [value,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm (u:ℝ)]
  exact_mod_cast hc

theorem Ready.val_ge (h : W.Ready) {u v : ℕ} (hv : 0 < v)
    (hc : 2 * W.L * (u:ℤ) ≤ W.total A * v) : (u:ℝ)/v ≤ W.value A := by
  have hL : (0:ℝ) < W.L := Int.cast_pos.mpr h.hL
  rw [value,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (u:ℝ)]
  exact_mod_cast hc

theorem Certified.separated (h : W.Certified A) (ha : A.Certified) (h0 : 0 < A.start)
    (X : Finset E) (hs : Sep A.start X) :
    -(X.card:ℝ)*W.value A ≤ energy X := by
  refine ha.scaled_energy h0 h.toReady.sigma_ge h.hH h.hL h.spec (h.toReady.bound h0 h.cells h.rays) ?_ X hs
  have hL : (0:ℝ) < W.L := Int.cast_pos.mpr h.hL
  rw [value,mul_div_cancel₀ _ (by positivity)]
  exact le_rfl

end LJ.Tri.Axis
