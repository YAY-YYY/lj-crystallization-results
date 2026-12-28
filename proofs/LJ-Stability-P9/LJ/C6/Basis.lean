import LJ.Modes

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C6
open LJ.Tri LJ.Pack
def basis0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg0 : ModeOK 9 0 (fun j => basis0.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis0,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  
def basis1 : List ℤ := [0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg1 : ModeOK 9 1 (fun j => basis1.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis1,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis2 : List ℤ := [-137438953472, 0, 103079215104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg2 : ModeOK 9 2 (fun j => basis2.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis2,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis3 : List ℤ := [0, -206158430208, 0, 85899345920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg3 : ModeOK 9 3 (fun j => basis3.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis3,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis4 : List ℤ := [103079215104, 0, -257698037760, 0, 75161927680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg4 : ModeOK 9 4 (fun j => basis4.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis4,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis5 : List ℤ := [0, 257698037760, 0, -300647710720, 0, 67645734912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg5 : ModeOK 9 5 (fun j => basis5.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis5,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis6 : List ℤ := [-85899345920, 0, 450971566080, 0, -338228674560, 0, 62008590336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg6 : ModeOK 9 6 (fun j => basis6.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis6,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis7 : List ℤ := [0, -300647710720, 0, 676457349120, 0, -372051542016, 0, 57579405312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg7 : ModeOK 9 7 (fun j => basis7.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis7,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis8 : List ℤ := [75161927680, 0, -676457349120, 0, 930128855040, 0, -403055837184, 0, 53980692480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg8 : ModeOK 9 8 (fun j => basis8.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis8,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis9 : List ℤ := [0, 338228674560, 0, -1240171806720, 0, 1209167511552, 0, -431845539840, 0, 50981765120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg9 : ModeOK 9 9 (fun j => basis9.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis9,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis10 : List ℤ := [-67645734912, 0, 930128855040, 0, -2015279185920, 0, 1511459389440, 0, -458835886080, 0, 48432676864, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg10 : ModeOK 9 10 (fun j => basis10.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis10,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis11 : List ℤ := [0, -372051542016, 0, 2015279185920, 0, -3022918778880, 0, 1835343544320, 0, -484326768640, 0, 46231191552, 0, 0, 0, 0, 0, 0, 0, 0]
theorem leg11 : ModeOK 9 11 (fun j => basis11.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis11,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis12 : List ℤ := [62008590336, 0, -1209167511552, 0, 3778648473600, 0, -4282468270080, 0, 2179470458880, 0, -508543107072, 0, 44304891904, 0, 0, 0, 0, 0, 0, 0]
theorem leg12 : ModeOK 9 12 (fun j => basis12.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis12,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis13 : List ℤ := [0, 403055837184, 0, -3022918778880, 0, 6423702405120, 0, -5811921223680, 0, 2542715535360, 0, -531658702848, 0, 42600857600, 0, 0, 0, 0, 0, 0]
theorem leg13 : ModeOK 9 13 (fun j => basis13.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis13,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis14 : List ℤ := [-57579405312, 0, 1511459389440, 0, -6423702405120, 0, 10170862141440, 0, -7628146606080, 0, 2924122865664, 0, -553811148800, 0, 41079398400, 0, 0, 0, 0, 0]
theorem leg14 : ModeOK 9 14 (fun j => basis14.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis14,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis15 : List ℤ := [0, -431845539840, 0, 4282468270080, 0, -12205034569728, 0, 15256293212160, 0, -9747076218880, 0, 3322866892800, 0, -575111577600, 0, 39710085120, 0, 0, 0, 0]
theorem leg15 : ModeOK 9 15 (fun j => basis15.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis15,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis16 : List ℤ := [53980692480, 0, -1835343544320, 0, 10170862141440, 0, -21358810497024, 0, 21930921492480, 0, -12183845273600, 0, 3738225254400, 0, -595651276800, 0, 38469144960, 0, 0, 0]
theorem leg16 : ModeOK 9 16 (fun j => basis16.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis16,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis17 : List ℤ := [0, 458835886080, 0, -5811921223680, 0, 21358810497024, 0, -35089474387968, 0, 30459613184000, 0, -14952901017600, 0, 4169558937600, 0, -615506319360, 0, 37337699520, 0, 0]
theorem leg17 : ModeOK 9 17 (fun j => basis17.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis17,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis18 : List ℤ := [-50981765120, 0, 2179470458880, 0, -15256293212160, 0, 40937720119296, 0, -54827303731200, 0, 41120477798400, 0, -18068088729600, 0, 4616297395200, 0, -634740891840, 0, 36300541200, 0]
theorem leg18 : ModeOK 9 18 (fun j => basis18.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis18,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basis19 : List ℤ := [0, -484326768640, 0, 7628146606080, 0, -35089474387968, 0, 73103071641600, 0, -82240955596800, 0, 54204266188800, 0, -21542721177600, 0, 5077927134720, 0, -653409741600, 0, 35345263800]
theorem leg19 : ModeOK 9 19 (fun j => basis19.getD j 0) := by
  intro p t
  norm_num [horner,deg,basis19,List.getD,alt,Spin.leg,Finset.sum_range_succ,Nat.choose]
  ring
def basisList : List (List ℤ) := [basis0,basis1,basis2,basis3,basis4,basis5,basis6,basis7,basis8,basis9,basis10,basis11,basis12,basis13,basis14,basis15,basis16,basis17,basis18,basis19]
def powers : Basis := fun i j => (basisList.getD i []).getD j 0
theorem basis_sound : BasisOK 9 powers := by
  intro k hk
  change k ≤ 19 at hk
  interval_cases k
  · exact leg0
  · exact leg1
  · exact leg2
  · exact leg3
  · exact leg4
  · exact leg5
  · exact leg6
  · exact leg7
  · exact leg8
  · exact leg9
  · exact leg10
  · exact leg11
  · exact leg12
  · exact leg13
  · exact leg14
  · exact leg15
  · exact leg16
  · exact leg17
  · exact leg18
  · exact leg19
end LJ.C6
