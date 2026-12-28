import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Bound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Equal particles on two cosets in Euclidean three-space
Coordinates are arbitrary, without any reduction, orthogonality or volume constraint.
-/
noncomputable section
namespace LJ

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Coords := Fin 3 → ℝ
abbrev Z3 := ℤ × ℤ × ℤ
abbrev Site := Bool × Z3

def z (n : Z3) : Coords := ![n.1, n.2.1, n.2.2]

@[simp] theorem z_zero : z 0 = 0 := by ext i; fin_cases i <;> simp [z]
@[simp] theorem z_add (n m : Z3) : z (n+m) = z n + z m := by
  ext i; fin_cases i <;> simp [z]
@[simp] theorem z_sub (n m : Z3) : z (n-m) = z n - z m := by
  ext i; fin_cases i <;> simp [z]

theorem z_inj : Function.Injective z := by
  intro n m e
  have h := congrFun e 0
  have j := congrFun e 1
  have k := congrFun e 2
  simp [z] at h j k
  exact Prod.ext h (Prod.ext j k)

structure Cell where
  B : Coords ≃L[ℝ] E
  d : E
  disjoint : ∀ n : Z3, B (z n) ≠ d

def origin : Site := (false, 0)

namespace Cell
variable (C : Cell)

def lat (n : Z3) : E := C.B (z n)
def pt (s : Site) : E := C.lat s.2 + if s.1 then C.d else 0
def points : Set E := Set.range C.pt
def radius (s : Site) := ‖C.pt s‖
def term (p : ℕ) (s : Site) : ℝ := 1 / (C.radius s)^p
def S (p : ℕ) : ℝ := ∑' s, C.term p s
def energy : ℝ := C.S 12 / 2 - C.S 6

@[simp] theorem lat_zero : C.lat 0 = 0 := by simp [lat]
@[simp] theorem lat_add (n m : Z3) : C.lat (n+m) = C.lat n + C.lat m := by simp [lat]
@[simp] theorem lat_sub (n m : Z3) : C.lat (n-m) = C.lat n - C.lat m := by simp [lat]
@[simp] theorem pt_false (n : Z3) : C.pt (false,n) = C.lat n := by simp [pt]
@[simp] theorem pt_true (n : Z3) : C.pt (true,n) = C.lat n + C.d := by simp [pt]
@[simp] theorem pt_origin : C.pt origin = 0 := by simp [origin]
theorem lat_inj : Function.Injective C.lat := C.B.injective.comp z_inj
theorem pt_inj : Function.Injective C.pt := by
  rintro ⟨a,n⟩ ⟨b,m⟩ e
  cases a <;> cases b <;> simp only [pt_false, pt_true, add_left_inj] at e
  · rw [C.lat_inj e]
  · exact (C.disjoint (n-m) (by change C.lat (n-m) = _; rw [lat_sub, e]; abel)).elim
  · exact (C.disjoint (m-n) (by change C.lat (m-n) = _; rw [lat_sub, ← e]; abel)).elim
  · rw [C.lat_inj e]

@[simp] theorem radius_eq_zero {s : Site} : C.radius s = 0 ↔ s = origin := by
  rw [radius, norm_eq_zero, ← C.pt_origin, C.pt_inj.eq_iff]

theorem radius_pos {s : Site} (h : s ≠ origin) : 0 < C.radius s :=
  lt_of_le_of_ne (norm_nonneg _) (Ne.symm (mt (C.radius_eq_zero).mp h))

@[simp] theorem term_origin {p : ℕ} (hp : p ≠ 0) : C.term p origin = 0 := by
  simp [term, radius, hp]
theorem term_nonneg (p : ℕ) (s : Site) : 0 ≤ C.term p s := by
  unfold term radius
  positivity

theorem term_pos (p : ℕ) {s : Site} (h : s ≠ origin) : 0 < C.term p s :=
  one_div_pos.mpr (pow_pos (C.radius_pos h) _)

end Cell
end LJ
