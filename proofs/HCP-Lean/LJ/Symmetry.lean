import LJ.Rigidity

/-! Reindexing absolutely summable series by two or three images under a permutation. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


variable {α : Type} {f : α → ℝ} {r : ℝ}

def two (g : Equiv.Perm α) (f : α → ℝ) (s : α) := (f s+f (g s))/2
def three (g : Equiv.Perm α) (f : α → ℝ) (s : α) := (f s+f (g s)+f (g (g s)))/3

theorem sum_two (g : Equiv.Perm α) (h : HasSum f r) : HasSum (two g f) r := by
  have b := (h.add (g.hasSum_iff.mpr h)).div_const 2
  rw [show (r+r)/2=r by ring] at b
  exact b

theorem sum_three (g : Equiv.Perm α) (h : HasSum f r) : HasSum (three g f) r := by
  have b := ((h.add (g.hasSum_iff.mpr h)).add ((g.trans g).hasSum_iff.mpr h)).div_const 3
  rw [show (r+r+r)/3=r by ring] at b
  exact b

theorem radial_identity (X r : ℝ) :
    slope (X*r)*r = 6/X^7 * (X^3*(1/r^3)-1/r^6) := by
  by_cases h : r = 0
  · simp [h]
  by_cases h' : X = 0
  · simp [h',slope]
  unfold slope
  field_simp
  ring

end LJ.Rigid
end
