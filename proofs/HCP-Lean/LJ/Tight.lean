import LJ.Coordination
import LJ.Reduced
import LJ.Ball1080
import LJ.Ball1135

/-! Sharper bounds on the lengths of the two generating translations. -/
noncomputable section
namespace LJ.Cell
open IP
variable {C : Cell}

open B1080 in
theorem count1080 (he : C.energy ≤ -(861 / 100)) :
    8 < (C.near (1080/1000)).card := by
  have h := from_covers C (s := 19/10) (R := 1080/1000) (L := L)
    (by norm_num) (by norm_num) (by norm_num [a,L]) (by norm_num [b,L])
    spec inside outside (by decide) (by norm_num) (by norm_num)
  rw [origin_value] at h
  exact count_lo h he (by norm_num [L]) (by norm_num [m]) (by norm_num [L,m])

open B1135 in
theorem count1135 (he : C.energy ≤ -(861 / 100)) :
    10 < (C.near (1135/1000)).card := by
  have h := from_covers C (s := 19/10) (R := 1135/1000) (L := L)
    (by norm_num) (by norm_num) (by norm_num [a,L]) (by norm_num [b,L])
    spec inside outside (by decide) (by norm_num) (by norm_num)
  rw [origin_value] at h
  exact count_lo h he (by norm_num [L]) (by norm_num [m]) (by norm_num [L,m])

theorem tight (he : C.energy ≤ -(861/100)) : C.Tight where
  sep := fun hi => separated he hi
  close := count891 he
  ten := count1100 he
  eleven := count1150 he
  twelve := count1230 he
  nine := count1080 he
  more := count1135 he

end LJ.Cell
end
