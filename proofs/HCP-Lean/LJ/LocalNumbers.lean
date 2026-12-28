import LJ.Exact

/-! Small direct evaluations for a derivative bound near the HCP minimizer. -/
namespace LJ.Ewald
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem test30 : Exact.units 7 1000 667 3 0 = 1443844812226972 := by decide +kernel
theorem test60 : Exact.units 7 1000 665 6 0 = 1219331675559109 := by decide +kernel
theorem test31 : Exact.units 7 1000 665 3 1 = 727478585675707 := by decide +kernel
theorem test61 : Exact.units 7 1000 665 6 1 = 613787341471292 := by decide +kernel
theorem test32 : Exact.units 7 1000 665 3 2 = 706262551275267 := by decide +kernel
theorem test62 : Exact.units 7 1000 667 6 2 = 602817087939500 := by decide +kernel

end LJ.Ewald
