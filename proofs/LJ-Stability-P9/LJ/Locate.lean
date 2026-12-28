import LJ.Modes

/-! A cell is selected by the first upper knot strictly above the distance.
This works even if an intermediate data row contains repeated knots. -/
noncomputable section
namespace LJ.Tri
open Set
open scoped Classical
def radius (a : ℝ) := 1000*a

def Band.localCoord (i : Band) (x : ℝ) : ℝ :=
  (x-(i.a:ℝ)^2) / ((i.b:ℝ)^2-(i.a:ℝ)^2)

theorem Band.coord {i : Band} {u : ℝ} (ha : i.a ≤ u) (hb : u < i.b) :
    i.localCoord (u^2) ∈ Icc (0:ℝ) 1 ∧ i.sq (i.localCoord (u^2)) = u^2 := by
  have h0 : 0 ≤ u := (Nat.cast_nonneg i.a).trans ha
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg i.a) ha 2
  have hr := pow_lt_pow_left₀ hb h0 (by decide : 2 ≠ 0)
  have he : 0 < (i.b:ℝ)^2-(i.a:ℝ)^2 := by linarith
  unfold localCoord sq
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hl) he.le, (div_le_iff₀ he).mpr (by linarith)⟩, ?_⟩
  field_simp
  ring

namespace Mesh
variable (M : Mesh)
def Active (r : ℝ) : Prop := M.node 0 ≤ radius r ∧ radius r < M.node M.size

def seek (r : ℝ) : ℕ :=
  if h : ∃ i : ℕ, radius r < M.node (i+1) then Nat.find h else 0

def param (r : ℝ) := (M.band (M.seek r)).localCoord (radius r ^ 2)

variable {M} {r s : ℝ}

theorem Active.exists (h : M.Active r) : ∃ i : ℕ, radius r < M.node (i+1) := by
  have hn : M.size ≠ 0 := by
    intro e
    have hh := h.2
    rw [e] at hh
    exact not_lt_of_ge h.1 hh
  exact ⟨M.size-1,by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)];exact h.2⟩

theorem Active.lt_size (h : M.Active r) : M.seek r < M.size := by
  have hn : M.size ≠ 0 := by
    intro e
    have hh := h.2
    rw [e] at hh
    exact not_lt_of_ge h.1 hh
  rw [seek,dif_pos h.exists]
  have he : radius r < M.node (M.size-1+1) := by
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)];exact h.2
  exact lt_of_le_of_lt (Nat.find_min' h.exists he) (by omega)

theorem Active.mono (h : M.Active r) (g : M.Active s) (hrs : r ≤ s) :
    M.seek r ≤ M.seek s := by
  rw [seek,seek,dif_pos h.exists,dif_pos g.exists]
  apply Nat.find_min'
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrs (by norm_num : (0:ℝ) ≤ 1000))
    (Nat.find_spec g.exists)

theorem Active.limits (h : M.Active r) :
    (M.band (M.seek r)).a ≤ radius r ∧ radius r < (M.band (M.seek r)).b := by
  rw [seek,dif_pos h.exists]
  refine ⟨?_, Nat.find_spec h.exists⟩
  change (M.node (Nat.find h.exists):ℝ) ≤ radius r
  generalize he : Nat.find h.exists = n
  cases n with
  | zero => exact h.1
  | succ n => exact le_of_not_gt (Nat.find_min h.exists (show n < Nat.find h.exists by omega))

theorem Active.pt (h : M.Active r) : M.param r ∈ Icc (0:ℝ) 1 :=
  (Band.coord h.limits.1 h.limits.2).1

theorem Active.sq (h : M.Active r) : (M.band (M.seek r)).sq (M.param r) = radius r ^ 2 :=
  (Band.coord h.limits.1 h.limits.2).2

theorem Active.sum_pos (h : M.Active r) : 0 < (M.band (M.seek r)).sum := by
  have hh := h.limits.2
  have h0 := (Nat.cast_nonneg (α:=ℝ) _).trans h.1
  have hb := Nat.cast_pos (α:=ℝ) |>.mp (h0.trans_lt hh)
  unfold Band.sum; omega

end Mesh
end LJ.Tri
end
