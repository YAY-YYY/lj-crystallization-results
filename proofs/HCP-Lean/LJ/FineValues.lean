import LJ.FineBounds
import LJ.Fine3000
import LJ.Fine3001
import LJ.Fine3010
import LJ.Fine3011
import LJ.Fine3100
import LJ.Fine3101
import LJ.Fine3110
import LJ.Fine3111
import LJ.Fine6000
import LJ.Fine6001
import LJ.Fine6100
import LJ.Fine6101

/-! Assembly of all twelve independently checked coset sums. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open Code

private theorem certified30 : Verified 3 0 14417989781066613198320 := by
  constructor
  · rw [Code.total,fine3000,fine3001]
  · change Code.total 34 3 0 true = _
    rw [Code.total,fine3010,fine3011]

private theorem certified31 : Verified 3 1 7225499639583784362522 := by
  constructor
  · rw [Code.total,fine3100,fine3101]
  · change Code.total 34 3 1 true = _
    rw [Code.total,fine3110,fine3111]

private theorem certified60 : Verified 6 0 12139129463673787406286 := by
  constructor
  · rw [Code.total,fine6000,fine6001]
  · change Code.total 34 6 0 false = _
    rw [Code.total,fine6000,fine6001]

private theorem certified61 : Verified 6 1 6074831177280788568028 := by
  constructor
  · rw [Code.total,fine6100,fine6101]
  · change Code.total 34 6 1 false = _
    rw [Code.total,fine6100,fine6101]

theorem values : Values := values_of_checks certified30 certified31 certified60 certified61

end LJ.Ewald
end
