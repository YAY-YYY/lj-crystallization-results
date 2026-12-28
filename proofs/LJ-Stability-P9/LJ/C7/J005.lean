import LJ.C7.Offers
import LJ.C7.F016
import LJ.C7.F017

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
theorem z2_5_20_ok : Q.Covered grid (book g offers) (2,5,20) cube :=
  (Q.Covered.free z2_5_20_)
theorem z2_5_21_ok : Q.Covered grid (book g offers) (2,5,21) cube :=
  (Q.Covered.free z2_5_21_)
theorem z2_5_22_ok : Q.Covered grid (book g offers) (2,5,22) cube :=
  (Q.Covered.split 1 (Q.Covered.split 1 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z2_5_22_llll) (Q.Covered.free z2_5_22_lllr)) (Q.Covered.split 2 (Q.Covered.free z2_5_22_llrl) (Q.Covered.free z2_5_22_llrr))) (Q.Covered.split 2 (Q.Covered.free z2_5_22_lrl) (Q.Covered.split 2 (Q.Covered.free z2_5_22_lrrl) (Q.Covered.free z2_5_22_lrrr)))) (Q.Covered.split 2 (Q.Covered.free z2_5_22_rl) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z2_5_22_rrll) (Q.Covered.split 2 (Q.Covered.free z2_5_22_rrlrl) (Q.Covered.free z2_5_22_rrlrr))) (Q.Covered.free z2_5_22_rrr))))
theorem z2_5_23_ok : Q.Covered grid (book g offers) (2,5,23) cube :=
  (Q.Covered.free z2_5_23_)
theorem z2_5_24_ok : Q.Covered grid (book g offers) (2,5,24) cube :=
  (Q.Covered.free z2_5_24_)
theorem z2_6_6_ok : Q.Covered grid (book g offers) (2,6,6) cube :=
  (Q.Covered.free z2_6_6_)
theorem z2_6_7_ok : Q.Covered grid (book g offers) (2,6,7) cube :=
  (Q.Covered.free z2_6_7_)
theorem z2_6_8_ok : Q.Covered grid (book g offers) (2,6,8) cube :=
  (Q.Covered.free z2_6_8_)
theorem z2_6_9_ok : Q.Covered grid (book g offers) (2,6,9) cube :=
  (Q.Covered.free z2_6_9_)
theorem z2_6_10_ok : Q.Covered grid (book g offers) (2,6,10) cube :=
  (Q.Covered.free z2_6_10_)
theorem z2_6_11_ok : Q.Covered grid (book g offers) (2,6,11) cube :=
  (Q.Covered.free z2_6_11_)
theorem z2_6_12_ok : Q.Covered grid (book g offers) (2,6,12) cube :=
  (Q.Covered.free z2_6_12_)
theorem z2_6_13_ok : Q.Covered grid (book g offers) (2,6,13) cube :=
  (Q.Covered.free z2_6_13_)
theorem z2_6_14_ok : Q.Covered grid (book g offers) (2,6,14) cube :=
  (Q.Covered.free z2_6_14_)
theorem z2_6_15_ok : Q.Covered grid (book g offers) (2,6,15) cube :=
  (Q.Covered.free z2_6_15_)
theorem z2_6_16_ok : Q.Covered grid (book g offers) (2,6,16) cube :=
  (Q.Covered.free z2_6_16_)
theorem z2_6_17_ok : Q.Covered grid (book g offers) (2,6,17) cube :=
  (Q.Covered.free z2_6_17_)
theorem z2_6_18_ok : Q.Covered grid (book g offers) (2,6,18) cube :=
  (Q.Covered.free z2_6_18_)
theorem z2_6_19_ok : Q.Covered grid (book g offers) (2,6,19) cube :=
  (Q.Covered.free z2_6_19_)
theorem z2_6_20_ok : Q.Covered grid (book g offers) (2,6,20) cube :=
  (Q.Covered.free z2_6_20_)
theorem z2_6_21_ok : Q.Covered grid (book g offers) (2,6,21) cube :=
  (Q.Covered.free z2_6_21_)
theorem z2_6_22_ok : Q.Covered grid (book g offers) (2,6,22) cube :=
  (Q.Covered.split 2 (Q.Covered.free z2_6_22_l) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z2_6_22_rll) (Q.Covered.split 2 (Q.Covered.free z2_6_22_rlrl) (Q.Covered.free z2_6_22_rlrr))) (Q.Covered.free z2_6_22_rr)))
theorem z2_6_23_ok : Q.Covered grid (book g offers) (2,6,23) cube :=
  (Q.Covered.free z2_6_23_)
theorem z2_6_24_ok : Q.Covered grid (book g offers) (2,6,24) cube :=
  (Q.Covered.free z2_6_24_)
theorem z2_7_7_ok : Q.Covered grid (book g offers) (2,7,7) cube :=
  (Q.Covered.free z2_7_7_)
theorem z2_7_8_ok : Q.Covered grid (book g offers) (2,7,8) cube :=
  (Q.Covered.free z2_7_8_)
theorem z2_7_9_ok : Q.Covered grid (book g offers) (2,7,9) cube :=
  (Q.Covered.free z2_7_9_)
theorem z2_7_10_ok : Q.Covered grid (book g offers) (2,7,10) cube :=
  (Q.Covered.free z2_7_10_)
theorem z2_7_11_ok : Q.Covered grid (book g offers) (2,7,11) cube :=
  (Q.Covered.free z2_7_11_)
theorem z2_7_12_ok : Q.Covered grid (book g offers) (2,7,12) cube :=
  (Q.Covered.free z2_7_12_)
theorem z2_7_13_ok : Q.Covered grid (book g offers) (2,7,13) cube :=
  (Q.Covered.free z2_7_13_)
theorem z2_7_14_ok : Q.Covered grid (book g offers) (2,7,14) cube :=
  (Q.Covered.free z2_7_14_)
theorem z2_7_15_ok : Q.Covered grid (book g offers) (2,7,15) cube :=
  (Q.Covered.free z2_7_15_)
theorem z2_7_16_ok : Q.Covered grid (book g offers) (2,7,16) cube :=
  (Q.Covered.free z2_7_16_)
theorem z2_7_17_ok : Q.Covered grid (book g offers) (2,7,17) cube :=
  (Q.Covered.free z2_7_17_)
theorem z2_7_18_ok : Q.Covered grid (book g offers) (2,7,18) cube :=
  (Q.Covered.free z2_7_18_)
theorem z2_7_19_ok : Q.Covered grid (book g offers) (2,7,19) cube :=
  (Q.Covered.free z2_7_19_)
theorem z2_7_20_ok : Q.Covered grid (book g offers) (2,7,20) cube :=
  (Q.Covered.free z2_7_20_)
theorem z2_7_21_ok : Q.Covered grid (book g offers) (2,7,21) cube :=
  (Q.Covered.free z2_7_21_)
theorem z2_7_22_ok : Q.Covered grid (book g offers) (2,7,22) cube :=
  (Q.Covered.split 2 (Q.Covered.free z2_7_22_l) (Q.Covered.split 2 (Q.Covered.free z2_7_22_rl) (Q.Covered.split 0 (Q.Covered.free z2_7_22_rrl) (Q.Covered.split 2 (Q.Covered.free z2_7_22_rrrl) (Q.Covered.free z2_7_22_rrrr)))))
theorem z2_7_23_ok : Q.Covered grid (book g offers) (2,7,23) cube :=
  (Q.Covered.free z2_7_23_)
theorem z2_7_24_ok : Q.Covered grid (book g offers) (2,7,24) cube :=
  (Q.Covered.free z2_7_24_)
theorem z2_8_8_ok : Q.Covered grid (book g offers) (2,8,8) cube :=
  (Q.Covered.free z2_8_8_)
theorem z2_8_9_ok : Q.Covered grid (book g offers) (2,8,9) cube :=
  (Q.Covered.free z2_8_9_)
theorem z2_8_10_ok : Q.Covered grid (book g offers) (2,8,10) cube :=
  (Q.Covered.free z2_8_10_)
theorem z2_8_11_ok : Q.Covered grid (book g offers) (2,8,11) cube :=
  (Q.Covered.free z2_8_11_)
theorem z2_8_12_ok : Q.Covered grid (book g offers) (2,8,12) cube :=
  (Q.Covered.free z2_8_12_)
theorem z2_8_13_ok : Q.Covered grid (book g offers) (2,8,13) cube :=
  (Q.Covered.free z2_8_13_)
theorem z2_8_14_ok : Q.Covered grid (book g offers) (2,8,14) cube :=
  (Q.Covered.free z2_8_14_)
theorem z2_8_15_ok : Q.Covered grid (book g offers) (2,8,15) cube :=
  (Q.Covered.free z2_8_15_)
theorem z2_8_16_ok : Q.Covered grid (book g offers) (2,8,16) cube :=
  (Q.Covered.free z2_8_16_)
theorem z2_8_17_ok : Q.Covered grid (book g offers) (2,8,17) cube :=
  (Q.Covered.free z2_8_17_)
theorem z2_8_18_ok : Q.Covered grid (book g offers) (2,8,18) cube :=
  (Q.Covered.free z2_8_18_)
theorem z2_8_19_ok : Q.Covered grid (book g offers) (2,8,19) cube :=
  (Q.Covered.free z2_8_19_)
theorem z2_8_20_ok : Q.Covered grid (book g offers) (2,8,20) cube :=
  (Q.Covered.free z2_8_20_)
theorem z2_8_21_ok : Q.Covered grid (book g offers) (2,8,21) cube :=
  (Q.Covered.free z2_8_21_)
theorem z2_8_22_ok : Q.Covered grid (book g offers) (2,8,22) cube :=
  (Q.Covered.free z2_8_22_)
theorem z2_8_23_ok : Q.Covered grid (book g offers) (2,8,23) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z2_8_23_lll) (Q.Covered.free z2_8_23_llr)) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z2_8_23_lrll) (Q.Covered.free z2_8_23_lrlr)) (Q.Covered.free z2_8_23_lrr))) (Q.Covered.free z2_8_23_r))
theorem z2_8_24_ok : Q.Covered grid (book g offers) (2,8,24) cube :=
  (Q.Covered.free z2_8_24_)
theorem z2_9_9_ok : Q.Covered grid (book g offers) (2,9,9) cube :=
  (Q.Covered.free z2_9_9_)
theorem z2_9_10_ok : Q.Covered grid (book g offers) (2,9,10) cube :=
  (Q.Covered.free z2_9_10_)
theorem z2_9_11_ok : Q.Covered grid (book g offers) (2,9,11) cube :=
  (Q.Covered.free z2_9_11_)
theorem z2_9_12_ok : Q.Covered grid (book g offers) (2,9,12) cube :=
  (Q.Covered.free z2_9_12_)
theorem z2_9_13_ok : Q.Covered grid (book g offers) (2,9,13) cube :=
  (Q.Covered.free z2_9_13_)
theorem z2_9_14_ok : Q.Covered grid (book g offers) (2,9,14) cube :=
  (Q.Covered.free z2_9_14_)
theorem z2_9_15_ok : Q.Covered grid (book g offers) (2,9,15) cube :=
  (Q.Covered.free z2_9_15_)
theorem z2_9_16_ok : Q.Covered grid (book g offers) (2,9,16) cube :=
  (Q.Covered.free z2_9_16_)
theorem z2_9_17_ok : Q.Covered grid (book g offers) (2,9,17) cube :=
  (Q.Covered.free z2_9_17_)
theorem z2_9_18_ok : Q.Covered grid (book g offers) (2,9,18) cube :=
  (Q.Covered.free z2_9_18_)
theorem z2_9_19_ok : Q.Covered grid (book g offers) (2,9,19) cube :=
  (Q.Covered.free z2_9_19_)
theorem z2_9_20_ok : Q.Covered grid (book g offers) (2,9,20) cube :=
  (Q.Covered.free z2_9_20_)
theorem z2_9_21_ok : Q.Covered grid (book g offers) (2,9,21) cube :=
  (Q.Covered.free z2_9_21_)
theorem z2_9_22_ok : Q.Covered grid (book g offers) (2,9,22) cube :=
  (Q.Covered.free z2_9_22_)
theorem z2_9_23_ok : Q.Covered grid (book g offers) (2,9,23) cube :=
  (Q.Covered.free z2_9_23_)
theorem z2_9_24_ok : Q.Covered grid (book g offers) (2,9,24) cube :=
  (Q.Covered.free z2_9_24_)
theorem z2_10_10_ok : Q.Covered grid (book g offers) (2,10,10) cube :=
  (Q.Covered.free z2_10_10_)
theorem z2_10_11_ok : Q.Covered grid (book g offers) (2,10,11) cube :=
  (Q.Covered.free z2_10_11_)
theorem z2_10_12_ok : Q.Covered grid (book g offers) (2,10,12) cube :=
  (Q.Covered.free z2_10_12_)
theorem z2_10_13_ok : Q.Covered grid (book g offers) (2,10,13) cube :=
  (Q.Covered.free z2_10_13_)
theorem z2_10_14_ok : Q.Covered grid (book g offers) (2,10,14) cube :=
  (Q.Covered.free z2_10_14_)
theorem z2_10_15_ok : Q.Covered grid (book g offers) (2,10,15) cube :=
  (Q.Covered.free z2_10_15_)
theorem z2_10_16_ok : Q.Covered grid (book g offers) (2,10,16) cube :=
  (Q.Covered.free z2_10_16_)
theorem z2_10_17_ok : Q.Covered grid (book g offers) (2,10,17) cube :=
  (Q.Covered.free z2_10_17_)
theorem z2_10_18_ok : Q.Covered grid (book g offers) (2,10,18) cube :=
  (Q.Covered.free z2_10_18_)
theorem z2_10_19_ok : Q.Covered grid (book g offers) (2,10,19) cube :=
  (Q.Covered.free z2_10_19_)
theorem z2_10_20_ok : Q.Covered grid (book g offers) (2,10,20) cube :=
  (Q.Covered.free z2_10_20_)
theorem z2_10_21_ok : Q.Covered grid (book g offers) (2,10,21) cube :=
  (Q.Covered.free z2_10_21_)
theorem z2_10_22_ok : Q.Covered grid (book g offers) (2,10,22) cube :=
  (Q.Covered.free z2_10_22_)
theorem z2_10_23_ok : Q.Covered grid (book g offers) (2,10,23) cube :=
  (Q.Covered.free z2_10_23_)
theorem z2_10_24_ok : Q.Covered grid (book g offers) (2,10,24) cube :=
  (Q.Covered.free z2_10_24_)
theorem z2_11_11_ok : Q.Covered grid (book g offers) (2,11,11) cube :=
  (Q.Covered.free z2_11_11_)
theorem z2_11_12_ok : Q.Covered grid (book g offers) (2,11,12) cube :=
  (Q.Covered.free z2_11_12_)
theorem z2_11_13_ok : Q.Covered grid (book g offers) (2,11,13) cube :=
  (Q.Covered.free z2_11_13_)
theorem z2_11_14_ok : Q.Covered grid (book g offers) (2,11,14) cube :=
  (Q.Covered.free z2_11_14_)
theorem z2_11_15_ok : Q.Covered grid (book g offers) (2,11,15) cube :=
  (Q.Covered.free z2_11_15_)
theorem z2_11_16_ok : Q.Covered grid (book g offers) (2,11,16) cube :=
  (Q.Covered.free z2_11_16_)
theorem z2_11_17_ok : Q.Covered grid (book g offers) (2,11,17) cube :=
  (Q.Covered.free z2_11_17_)
theorem z2_11_18_ok : Q.Covered grid (book g offers) (2,11,18) cube :=
  (Q.Covered.free z2_11_18_)
theorem z2_11_19_ok : Q.Covered grid (book g offers) (2,11,19) cube :=
  (Q.Covered.free z2_11_19_)
theorem z2_11_20_ok : Q.Covered grid (book g offers) (2,11,20) cube :=
  (Q.Covered.free z2_11_20_)
theorem z2_11_21_ok : Q.Covered grid (book g offers) (2,11,21) cube :=
  (Q.Covered.free z2_11_21_)
theorem z2_11_22_ok : Q.Covered grid (book g offers) (2,11,22) cube :=
  (Q.Covered.free z2_11_22_)
theorem z2_11_23_ok : Q.Covered grid (book g offers) (2,11,23) cube :=
  (Q.Covered.free z2_11_23_)
theorem z2_11_24_ok : Q.Covered grid (book g offers) (2,11,24) cube :=
  (Q.Covered.free z2_11_24_)
theorem z2_12_12_ok : Q.Covered grid (book g offers) (2,12,12) cube :=
  (Q.Covered.free z2_12_12_)
theorem z2_12_13_ok : Q.Covered grid (book g offers) (2,12,13) cube :=
  (Q.Covered.free z2_12_13_)
theorem z2_12_14_ok : Q.Covered grid (book g offers) (2,12,14) cube :=
  (Q.Covered.free z2_12_14_)
theorem z2_12_15_ok : Q.Covered grid (book g offers) (2,12,15) cube :=
  (Q.Covered.free z2_12_15_)
theorem z2_12_16_ok : Q.Covered grid (book g offers) (2,12,16) cube :=
  (Q.Covered.free z2_12_16_)
theorem z2_12_17_ok : Q.Covered grid (book g offers) (2,12,17) cube :=
  (Q.Covered.free z2_12_17_)
theorem z2_12_18_ok : Q.Covered grid (book g offers) (2,12,18) cube :=
  (Q.Covered.free z2_12_18_)
theorem z2_12_19_ok : Q.Covered grid (book g offers) (2,12,19) cube :=
  (Q.Covered.free z2_12_19_)
theorem z2_12_20_ok : Q.Covered grid (book g offers) (2,12,20) cube :=
  (Q.Covered.free z2_12_20_)
theorem z2_12_21_ok : Q.Covered grid (book g offers) (2,12,21) cube :=
  (Q.Covered.free z2_12_21_)
theorem z2_12_22_ok : Q.Covered grid (book g offers) (2,12,22) cube :=
  (Q.Covered.free z2_12_22_)
theorem z2_12_23_ok : Q.Covered grid (book g offers) (2,12,23) cube :=
  (Q.Covered.free z2_12_23_)
theorem z2_12_24_ok : Q.Covered grid (book g offers) (2,12,24) cube :=
  (Q.Covered.free z2_12_24_)
theorem z2_13_13_ok : Q.Covered grid (book g offers) (2,13,13) cube :=
  (Q.Covered.free z2_13_13_)
theorem z2_13_14_ok : Q.Covered grid (book g offers) (2,13,14) cube :=
  (Q.Covered.free z2_13_14_)
theorem z2_13_15_ok : Q.Covered grid (book g offers) (2,13,15) cube :=
  (Q.Covered.free z2_13_15_)
theorem z2_13_16_ok : Q.Covered grid (book g offers) (2,13,16) cube :=
  (Q.Covered.free z2_13_16_)
theorem z2_13_17_ok : Q.Covered grid (book g offers) (2,13,17) cube :=
  (Q.Covered.free z2_13_17_)
theorem z2_13_18_ok : Q.Covered grid (book g offers) (2,13,18) cube :=
  (Q.Covered.free z2_13_18_)
theorem z2_13_19_ok : Q.Covered grid (book g offers) (2,13,19) cube :=
  (Q.Covered.free z2_13_19_)
theorem z2_13_20_ok : Q.Covered grid (book g offers) (2,13,20) cube :=
  (Q.Covered.free z2_13_20_)
theorem z2_13_21_ok : Q.Covered grid (book g offers) (2,13,21) cube :=
  (Q.Covered.free z2_13_21_)
theorem z2_13_22_ok : Q.Covered grid (book g offers) (2,13,22) cube :=
  (Q.Covered.free z2_13_22_)
theorem z2_13_23_ok : Q.Covered grid (book g offers) (2,13,23) cube :=
  (Q.Covered.free z2_13_23_)
theorem z2_13_24_ok : Q.Covered grid (book g offers) (2,13,24) cube :=
  (Q.Covered.free z2_13_24_)
theorem z2_14_14_ok : Q.Covered grid (book g offers) (2,14,14) cube :=
  (Q.Covered.free z2_14_14_)
def keys005 : List Index := [(2,5,20),(2,5,21),(2,5,22),(2,5,23),(2,5,24),(2,6,6),(2,6,7),(2,6,8),(2,6,9),(2,6,10),(2,6,11),(2,6,12),(2,6,13),(2,6,14),(2,6,15),(2,6,16),(2,6,17),(2,6,18),(2,6,19),(2,6,20),(2,6,21),(2,6,22),(2,6,23),(2,6,24),(2,7,7),(2,7,8),(2,7,9),(2,7,10),(2,7,11),(2,7,12),(2,7,13),(2,7,14),(2,7,15),(2,7,16),(2,7,17),(2,7,18),(2,7,19),(2,7,20),(2,7,21),(2,7,22),(2,7,23),(2,7,24),(2,8,8),(2,8,9),(2,8,10),(2,8,11),(2,8,12),(2,8,13),(2,8,14),(2,8,15),(2,8,16),(2,8,17),(2,8,18),(2,8,19),(2,8,20),(2,8,21),(2,8,22),(2,8,23),(2,8,24),(2,9,9),(2,9,10),(2,9,11),(2,9,12),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,17),(2,9,18),(2,9,19),(2,9,20),(2,9,21),(2,9,22),(2,9,23),(2,9,24),(2,10,10),(2,10,11),(2,10,12),(2,10,13),(2,10,14),(2,10,15),(2,10,16),(2,10,17),(2,10,18),(2,10,19),(2,10,20),(2,10,21),(2,10,22),(2,10,23),(2,10,24),(2,11,11),(2,11,12),(2,11,13),(2,11,14),(2,11,15),(2,11,16),(2,11,17),(2,11,18),(2,11,19),(2,11,20),(2,11,21),(2,11,22),(2,11,23),(2,11,24),(2,12,12),(2,12,13),(2,12,14),(2,12,15),(2,12,16),(2,12,17),(2,12,18),(2,12,19),(2,12,20),(2,12,21),(2,12,22),(2,12,23),(2,12,24),(2,13,13),(2,13,14),(2,13,15),(2,13,16),(2,13,17),(2,13,18),(2,13,19),(2,13,20),(2,13,21),(2,13,22),(2,13,23),(2,13,24),(2,14,14)]
theorem ok005 : ∀ r ∈ keys005, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z2_5_20_ok g,
  List.forall_mem_cons.mpr ⟨z2_5_21_ok g,
  List.forall_mem_cons.mpr ⟨z2_5_22_ok g,
  List.forall_mem_cons.mpr ⟨z2_5_23_ok g,
  List.forall_mem_cons.mpr ⟨z2_5_24_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_6_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_7_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_8_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_9_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_10_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_11_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_12_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_13_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_14_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_15_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_16_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_17_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_18_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_19_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_20_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_21_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_22_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_23_ok g,
  List.forall_mem_cons.mpr ⟨z2_6_24_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_7_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_8_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_9_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_10_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_11_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_12_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_13_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_14_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_15_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_16_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_17_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_18_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_19_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_20_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_21_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_22_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_23_ok g,
  List.forall_mem_cons.mpr ⟨z2_7_24_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_8_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_9_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_10_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_11_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_12_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_13_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_14_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_15_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_16_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_17_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_18_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_19_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_20_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_21_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_22_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_23_ok g,
  List.forall_mem_cons.mpr ⟨z2_8_24_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_9_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_10_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_11_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_12_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_13_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_14_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_15_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_16_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_17_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_18_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_19_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_20_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_21_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_22_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_23_ok g,
  List.forall_mem_cons.mpr ⟨z2_9_24_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_10_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_11_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_12_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_13_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_14_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_15_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_16_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_17_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_18_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_19_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_20_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_21_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_22_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_23_ok g,
  List.forall_mem_cons.mpr ⟨z2_10_24_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_11_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_12_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_13_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_14_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_15_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_16_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_17_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_18_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_19_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_20_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_21_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_22_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_23_ok g,
  List.forall_mem_cons.mpr ⟨z2_11_24_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_12_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_13_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_14_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_15_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_16_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_17_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_18_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_19_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_20_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_21_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_22_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_23_ok g,
  List.forall_mem_cons.mpr ⟨z2_12_24_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_13_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_14_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_15_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_16_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_17_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_18_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_19_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_20_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_21_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_22_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_23_ok g,
  List.forall_mem_cons.mpr ⟨z2_13_24_ok g,
  List.forall_mem_cons.mpr ⟨z2_14_14_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
