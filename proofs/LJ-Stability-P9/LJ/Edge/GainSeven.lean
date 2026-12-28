import LJ.Edge.GainTable

/-! Seven rational squared chord lengths. All arithmetical checks are
performed by Lean's kernel on the complete 7 × 5 × 5 table. -/
noncomputable section
namespace LJ.Edge.Gain

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

def seven : List Row := [
  ⟨196,[0,33915,93087,782305,895093],[-17548,162,908,11496,17540]⟩,
  ⟨225,[0,1877,7409,48184,35689],[-817,7,79,809,564]⟩,
  ⟨324,[0,38311,618172,98279,41348],[-10018,306,10010,2384,-1141]⟩,
  ⟨361,[0,17147,236576,53692,16748],[-4274,151,4266,1450,-997]⟩,
  ⟨676,[0,849435,41460,16256,10310],[-14359,14351,743,-76,86]⟩,
  ⟨729,[0,59308,3291,1277,805],[-1085,1077,47,-9,2]⟩,
  ⟨1225,[64155,0,0,0,0],[64152,-4,-4,-4,-4]⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem seven_ok : Certified seven 10000 1225 1000000 16040 := by
  apply checkTable_sound
  decide +kernel

end LJ.Edge.Gain
end
