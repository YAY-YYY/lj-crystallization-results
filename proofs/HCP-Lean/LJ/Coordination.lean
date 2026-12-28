import LJ.CountRule
import LJ.Ball872
import LJ.Ball891
import LJ.Ball1100
import LJ.Ball1150
import LJ.Ball1230

/-! Five coordination estimates valid for every cell with energy at most −8.61. -/
noncomputable section
namespace LJ.Cell
open IP
variable {C : Cell}

open B872 in
theorem count872 (he : C.energy ≤ -(861 / 100)) :
    (C.near (872/1000)).card < 1 := by
  have h := from_covers C (s := 20/10) (R := 872/1000) (L := L)
    (by norm_num) (by norm_num) (by norm_num [a,L]) (by norm_num [b,L])
    spec inside outside (by decide) (by norm_num) (by norm_num)
  rw [origin_value] at h
  exact count_hi h he (by norm_num [L]) (by norm_num [m]) (by norm_num [L,m])

open B891 in
theorem count891 (he : C.energy ≤ -(861 / 100)) :
    (C.near (891/1000)).card < 2 := by
  have h := from_covers C (s := 18/10) (R := 891/1000) (L := L)
    (by norm_num) (by norm_num) (by norm_num [a,L]) (by norm_num [b,L])
    spec inside outside (by decide) (by norm_num) (by norm_num)
  rw [origin_value] at h
  exact count_hi h he (by norm_num [L]) (by norm_num [m]) (by norm_num [L,m])

open B1100 in
theorem count1100 (he : C.energy ≤ -(861 / 100)) :
    9 < (C.near (1100/1000)).card := by
  have h := from_covers C (s := 19/10) (R := 1100/1000) (L := L)
    (by norm_num) (by norm_num) (by norm_num [a,L]) (by norm_num [b,L])
    spec inside outside (by decide) (by norm_num) (by norm_num)
  rw [origin_value] at h
  exact count_lo h he (by norm_num [L]) (by norm_num [m]) (by norm_num [L,m])

open B1150 in
theorem count1150 (he : C.energy ≤ -(861 / 100)) :
    10 < (C.near (1150/1000)).card := by
  have h := from_covers C (s := 17/10) (R := 1150/1000) (L := L)
    (by norm_num) (by norm_num) (by norm_num [a,L]) (by norm_num [b,L])
    spec inside outside (by decide) (by norm_num) (by norm_num)
  rw [origin_value] at h
  exact count_lo h he (by norm_num [L]) (by norm_num [m]) (by norm_num [L,m])

open B1230 in
theorem count1230 (he : C.energy ≤ -(861 / 100)) :
    11 < (C.near (1230/1000)).card := by
  have h := from_covers C (s := 18/10) (R := 1230/1000) (L := L)
    (by norm_num) (by norm_num) (by norm_num [a,L]) (by norm_num [b,L])
    spec inside outside (by decide) (by norm_num) (by norm_num)
  rw [origin_value] at h
  exact count_lo h he (by norm_num [L]) (by norm_num [m]) (by norm_num [L,m])

theorem separated (he : C.energy ≤ -(861 / 100)) {i : Site} (hi : i ≠ origin) :
    872/1000 < C.radius i := by
  by_contra! h
  exact not_le_of_gt (count872 he) (Finset.card_pos.mpr ⟨i,mem_near.mpr ⟨hi,h⟩⟩)

end LJ.Cell
end
