import LJ.Trial30
import LJ.Trial31
import LJ.Trial60
import LJ.Trial61
import LJ.UniqueHCP

/-! A trial energy strictly below the thresholds of both reduction stages. -/

noncomputable section
namespace LJ
open Exact

set_option maxHeartbeats 1000000 in
theorem sharp_trial : axial (1333/2000) < -(861106/100000) := by
  have h3 : units 80 2000 1333 3 0 = 1445850617295380 := by
    rw [units, trial30, trial31]
  have h6 : units 18 2000 1333 6 0 = 1213836418152378 := by
    rw [units, trial60, trial61]
  have lo := (bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) h3).1
  have hi := (bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) h6).2
  rw [axial_lt_iff (by norm_num)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (by norm_num))
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num [grid]) lo 2)
  norm_num [grid, tail]

theorem bestHCP_sharp {p : Pos × Pos} (hp : BestHCP p) :
    (H p.1 p.2).energy < -(861106/100000) := by
  let b : Pos := ⟨1333/2000, by norm_num⟩
  let g := height b
  have h : (hcp g).optimum = axial (1333/2000) := by
    rw [← axial_hcp, show g.val ^ 2 = 1333/2000 from height_sq b]
  exact (bestHCP_le hp (hcp g).best g).trans_lt
    ((hcp g).normalized_energy.trans_lt (h.trans_lt sharp_trial))

end LJ
end
