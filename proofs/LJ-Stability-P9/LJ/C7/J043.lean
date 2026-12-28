import LJ.C7.Offers
import LJ.C7.F109
import LJ.C7.F110

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
theorem z7_13_21_ok : Q.Covered grid (book g offers) (7,13,21) cube :=
  (Q.Covered.free z7_13_21_)
theorem z7_13_22_ok : Q.Covered grid (book g offers) (7,13,22) cube :=
  (Q.Covered.free z7_13_22_)
theorem z7_13_23_ok : Q.Covered grid (book g offers) (7,13,23) cube :=
  (Q.Covered.free z7_13_23_)
theorem z7_13_24_ok : Q.Covered grid (book g offers) (7,13,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_13_24_l) (Q.Covered.free z7_13_24_r))
theorem z7_14_14_ok : Q.Covered grid (book g offers) (7,14,14) cube :=
  (Q.Covered.free z7_14_14_)
theorem z7_14_15_ok : Q.Covered grid (book g offers) (7,14,15) cube :=
  (Q.Covered.free z7_14_15_)
theorem z7_14_16_ok : Q.Covered grid (book g offers) (7,14,16) cube :=
  (Q.Covered.free z7_14_16_)
theorem z7_14_17_ok : Q.Covered grid (book g offers) (7,14,17) cube :=
  (Q.Covered.free z7_14_17_)
theorem z7_14_18_ok : Q.Covered grid (book g offers) (7,14,18) cube :=
  (Q.Covered.free z7_14_18_)
theorem z7_14_19_ok : Q.Covered grid (book g offers) (7,14,19) cube :=
  (Q.Covered.free z7_14_19_)
theorem z7_14_20_ok : Q.Covered grid (book g offers) (7,14,20) cube :=
  (Q.Covered.free z7_14_20_)
theorem z7_14_21_ok : Q.Covered grid (book g offers) (7,14,21) cube :=
  (Q.Covered.free z7_14_21_)
theorem z7_14_22_ok : Q.Covered grid (book g offers) (7,14,22) cube :=
  (Q.Covered.free z7_14_22_)
theorem z7_14_23_ok : Q.Covered grid (book g offers) (7,14,23) cube :=
  (Q.Covered.free z7_14_23_)
theorem z7_14_24_ok : Q.Covered grid (book g offers) (7,14,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_14_24_l) (Q.Covered.free z7_14_24_r))
theorem z7_15_15_ok : Q.Covered grid (book g offers) (7,15,15) cube :=
  (Q.Covered.free z7_15_15_)
theorem z7_15_16_ok : Q.Covered grid (book g offers) (7,15,16) cube :=
  (Q.Covered.free z7_15_16_)
theorem z7_15_17_ok : Q.Covered grid (book g offers) (7,15,17) cube :=
  (Q.Covered.free z7_15_17_)
theorem z7_15_18_ok : Q.Covered grid (book g offers) (7,15,18) cube :=
  (Q.Covered.free z7_15_18_)
theorem z7_15_19_ok : Q.Covered grid (book g offers) (7,15,19) cube :=
  (Q.Covered.free z7_15_19_)
theorem z7_15_20_ok : Q.Covered grid (book g offers) (7,15,20) cube :=
  (Q.Covered.free z7_15_20_)
theorem z7_15_21_ok : Q.Covered grid (book g offers) (7,15,21) cube :=
  (Q.Covered.free z7_15_21_)
theorem z7_15_22_ok : Q.Covered grid (book g offers) (7,15,22) cube :=
  (Q.Covered.free z7_15_22_)
theorem z7_15_23_ok : Q.Covered grid (book g offers) (7,15,23) cube :=
  (Q.Covered.free z7_15_23_)
theorem z7_15_24_ok : Q.Covered grid (book g offers) (7,15,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_15_24_l) (Q.Covered.free z7_15_24_r))
theorem z7_16_16_ok : Q.Covered grid (book g offers) (7,16,16) cube :=
  (Q.Covered.free z7_16_16_)
theorem z7_16_17_ok : Q.Covered grid (book g offers) (7,16,17) cube :=
  (Q.Covered.free z7_16_17_)
theorem z7_16_18_ok : Q.Covered grid (book g offers) (7,16,18) cube :=
  (Q.Covered.free z7_16_18_)
theorem z7_16_19_ok : Q.Covered grid (book g offers) (7,16,19) cube :=
  (Q.Covered.free z7_16_19_)
theorem z7_16_20_ok : Q.Covered grid (book g offers) (7,16,20) cube :=
  (Q.Covered.free z7_16_20_)
theorem z7_16_21_ok : Q.Covered grid (book g offers) (7,16,21) cube :=
  (Q.Covered.free z7_16_21_)
theorem z7_16_22_ok : Q.Covered grid (book g offers) (7,16,22) cube :=
  (Q.Covered.free z7_16_22_)
theorem z7_16_23_ok : Q.Covered grid (book g offers) (7,16,23) cube :=
  (Q.Covered.free z7_16_23_)
theorem z7_16_24_ok : Q.Covered grid (book g offers) (7,16,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_16_24_l) (Q.Covered.free z7_16_24_r))
theorem z7_17_17_ok : Q.Covered grid (book g offers) (7,17,17) cube :=
  (Q.Covered.free z7_17_17_)
theorem z7_17_18_ok : Q.Covered grid (book g offers) (7,17,18) cube :=
  (Q.Covered.free z7_17_18_)
theorem z7_17_19_ok : Q.Covered grid (book g offers) (7,17,19) cube :=
  (Q.Covered.free z7_17_19_)
theorem z7_17_20_ok : Q.Covered grid (book g offers) (7,17,20) cube :=
  (Q.Covered.free z7_17_20_)
theorem z7_17_21_ok : Q.Covered grid (book g offers) (7,17,21) cube :=
  (Q.Covered.free z7_17_21_)
theorem z7_17_22_ok : Q.Covered grid (book g offers) (7,17,22) cube :=
  (Q.Covered.free z7_17_22_)
theorem z7_17_23_ok : Q.Covered grid (book g offers) (7,17,23) cube :=
  (Q.Covered.free z7_17_23_)
theorem z7_17_24_ok : Q.Covered grid (book g offers) (7,17,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_17_24_l) (Q.Covered.split 2 (Q.Covered.free z7_17_24_rl) (Q.Covered.free z7_17_24_rr)))
theorem z7_18_18_ok : Q.Covered grid (book g offers) (7,18,18) cube :=
  (Q.Covered.free z7_18_18_)
theorem z7_18_19_ok : Q.Covered grid (book g offers) (7,18,19) cube :=
  (Q.Covered.free z7_18_19_)
theorem z7_18_20_ok : Q.Covered grid (book g offers) (7,18,20) cube :=
  (Q.Covered.free z7_18_20_)
theorem z7_18_21_ok : Q.Covered grid (book g offers) (7,18,21) cube :=
  (Q.Covered.free z7_18_21_)
theorem z7_18_22_ok : Q.Covered grid (book g offers) (7,18,22) cube :=
  (Q.Covered.free z7_18_22_)
theorem z7_18_23_ok : Q.Covered grid (book g offers) (7,18,23) cube :=
  (Q.Covered.free z7_18_23_)
theorem z7_18_24_ok : Q.Covered grid (book g offers) (7,18,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_18_24_l) (Q.Covered.split 2 (Q.Covered.free z7_18_24_rl) (Q.Covered.free z7_18_24_rr)))
theorem z7_19_19_ok : Q.Covered grid (book g offers) (7,19,19) cube :=
  (Q.Covered.free z7_19_19_)
theorem z7_19_20_ok : Q.Covered grid (book g offers) (7,19,20) cube :=
  (Q.Covered.free z7_19_20_)
theorem z7_19_21_ok : Q.Covered grid (book g offers) (7,19,21) cube :=
  (Q.Covered.free z7_19_21_)
theorem z7_19_22_ok : Q.Covered grid (book g offers) (7,19,22) cube :=
  (Q.Covered.free z7_19_22_)
theorem z7_19_23_ok : Q.Covered grid (book g offers) (7,19,23) cube :=
  (Q.Covered.free z7_19_23_)
theorem z7_19_24_ok : Q.Covered grid (book g offers) (7,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_19_24_l) (Q.Covered.free z7_19_24_r))
theorem z7_20_20_ok : Q.Covered grid (book g offers) (7,20,20) cube :=
  (Q.Covered.free z7_20_20_)
theorem z7_20_21_ok : Q.Covered grid (book g offers) (7,20,21) cube :=
  (Q.Covered.free z7_20_21_)
theorem z7_20_22_ok : Q.Covered grid (book g offers) (7,20,22) cube :=
  (Q.Covered.free z7_20_22_)
theorem z7_20_23_ok : Q.Covered grid (book g offers) (7,20,23) cube :=
  (Q.Covered.free z7_20_23_)
theorem z7_20_24_ok : Q.Covered grid (book g offers) (7,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_20_24_l) (Q.Covered.free z7_20_24_r))
theorem z7_21_21_ok : Q.Covered grid (book g offers) (7,21,21) cube :=
  (Q.Covered.free z7_21_21_)
theorem z7_21_22_ok : Q.Covered grid (book g offers) (7,21,22) cube :=
  (Q.Covered.free z7_21_22_)
theorem z7_21_23_ok : Q.Covered grid (book g offers) (7,21,23) cube :=
  (Q.Covered.free z7_21_23_)
theorem z7_21_24_ok : Q.Covered grid (book g offers) (7,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_21_24_l) (Q.Covered.free z7_21_24_r))
theorem z7_22_22_ok : Q.Covered grid (book g offers) (7,22,22) cube :=
  (Q.Covered.free z7_22_22_)
theorem z7_22_23_ok : Q.Covered grid (book g offers) (7,22,23) cube :=
  (Q.Covered.free z7_22_23_)
theorem z7_22_24_ok : Q.Covered grid (book g offers) (7,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z7_22_24_l) (Q.Covered.split 2 (Q.Covered.free z7_22_24_rl) (Q.Covered.free z7_22_24_rr)))
theorem z7_23_23_ok : Q.Covered grid (book g offers) (7,23,23) cube :=
  (Q.Covered.free z7_23_23_)
theorem z7_23_24_ok : Q.Covered grid (book g offers) (7,23,24) cube :=
  (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z7_23_24_ll) (Q.Covered.split 2 (Q.Covered.free z7_23_24_lrl) (Q.Covered.free z7_23_24_lrr))) (Q.Covered.split 2 (Q.Covered.free z7_23_24_rl) (Q.Covered.free z7_23_24_rr)))
theorem z8_8_8_ok : Q.Covered grid (book g offers) (8,8,8) cube :=
  (Q.Covered.free z8_8_8_)
theorem z8_8_9_ok : Q.Covered grid (book g offers) (8,8,9) cube :=
  (Q.Covered.free z8_8_9_)
theorem z8_8_10_ok : Q.Covered grid (book g offers) (8,8,10) cube :=
  (Q.Covered.free z8_8_10_)
theorem z8_8_11_ok : Q.Covered grid (book g offers) (8,8,11) cube :=
  (Q.Covered.free z8_8_11_)
theorem z8_8_12_ok : Q.Covered grid (book g offers) (8,8,12) cube :=
  (Q.Covered.free z8_8_12_)
theorem z8_8_13_ok : Q.Covered grid (book g offers) (8,8,13) cube :=
  (Q.Covered.free z8_8_13_)
theorem z8_8_14_ok : Q.Covered grid (book g offers) (8,8,14) cube :=
  (Q.Covered.free z8_8_14_)
theorem z8_8_15_ok : Q.Covered grid (book g offers) (8,8,15) cube :=
  (Q.Covered.free z8_8_15_)
theorem z8_8_16_ok : Q.Covered grid (book g offers) (8,8,16) cube :=
  (Q.Covered.free z8_8_16_)
theorem z8_8_17_ok : Q.Covered grid (book g offers) (8,8,17) cube :=
  (Q.Covered.free z8_8_17_)
theorem z8_8_18_ok : Q.Covered grid (book g offers) (8,8,18) cube :=
  (Q.Covered.free z8_8_18_)
theorem z8_8_19_ok : Q.Covered grid (book g offers) (8,8,19) cube :=
  (Q.Covered.free z8_8_19_)
theorem z8_8_20_ok : Q.Covered grid (book g offers) (8,8,20) cube :=
  (Q.Covered.free z8_8_20_)
theorem z8_8_21_ok : Q.Covered grid (book g offers) (8,8,21) cube :=
  (Q.Covered.free z8_8_21_)
theorem z8_8_22_ok : Q.Covered grid (book g offers) (8,8,22) cube :=
  (Q.Covered.free z8_8_22_)
theorem z8_8_23_ok : Q.Covered grid (book g offers) (8,8,23) cube :=
  (Q.Covered.free z8_8_23_)
theorem z8_8_24_ok : Q.Covered grid (book g offers) (8,8,24) cube :=
  (Q.Covered.free z8_8_24_)
theorem z8_9_9_ok : Q.Covered grid (book g offers) (8,9,9) cube :=
  (Q.Covered.free z8_9_9_)
theorem z8_9_10_ok : Q.Covered grid (book g offers) (8,9,10) cube :=
  (Q.Covered.free z8_9_10_)
theorem z8_9_11_ok : Q.Covered grid (book g offers) (8,9,11) cube :=
  (Q.Covered.free z8_9_11_)
theorem z8_9_12_ok : Q.Covered grid (book g offers) (8,9,12) cube :=
  (Q.Covered.free z8_9_12_)
theorem z8_9_13_ok : Q.Covered grid (book g offers) (8,9,13) cube :=
  (Q.Covered.free z8_9_13_)
theorem z8_9_14_ok : Q.Covered grid (book g offers) (8,9,14) cube :=
  (Q.Covered.free z8_9_14_)
theorem z8_9_15_ok : Q.Covered grid (book g offers) (8,9,15) cube :=
  (Q.Covered.free z8_9_15_)
theorem z8_9_16_ok : Q.Covered grid (book g offers) (8,9,16) cube :=
  (Q.Covered.free z8_9_16_)
theorem z8_9_17_ok : Q.Covered grid (book g offers) (8,9,17) cube :=
  (Q.Covered.free z8_9_17_)
theorem z8_9_18_ok : Q.Covered grid (book g offers) (8,9,18) cube :=
  (Q.Covered.free z8_9_18_)
theorem z8_9_19_ok : Q.Covered grid (book g offers) (8,9,19) cube :=
  (Q.Covered.free z8_9_19_)
theorem z8_9_20_ok : Q.Covered grid (book g offers) (8,9,20) cube :=
  (Q.Covered.free z8_9_20_)
theorem z8_9_21_ok : Q.Covered grid (book g offers) (8,9,21) cube :=
  (Q.Covered.free z8_9_21_)
theorem z8_9_22_ok : Q.Covered grid (book g offers) (8,9,22) cube :=
  (Q.Covered.free z8_9_22_)
theorem z8_9_23_ok : Q.Covered grid (book g offers) (8,9,23) cube :=
  (Q.Covered.free z8_9_23_)
theorem z8_9_24_ok : Q.Covered grid (book g offers) (8,9,24) cube :=
  (Q.Covered.free z8_9_24_)
theorem z8_10_10_ok : Q.Covered grid (book g offers) (8,10,10) cube :=
  (Q.Covered.free z8_10_10_)
theorem z8_10_11_ok : Q.Covered grid (book g offers) (8,10,11) cube :=
  (Q.Covered.free z8_10_11_)
theorem z8_10_12_ok : Q.Covered grid (book g offers) (8,10,12) cube :=
  (Q.Covered.free z8_10_12_)
theorem z8_10_13_ok : Q.Covered grid (book g offers) (8,10,13) cube :=
  (Q.Covered.free z8_10_13_)
theorem z8_10_14_ok : Q.Covered grid (book g offers) (8,10,14) cube :=
  (Q.Covered.free z8_10_14_)
theorem z8_10_15_ok : Q.Covered grid (book g offers) (8,10,15) cube :=
  (Q.Covered.free z8_10_15_)
theorem z8_10_16_ok : Q.Covered grid (book g offers) (8,10,16) cube :=
  (Q.Covered.free z8_10_16_)
theorem z8_10_17_ok : Q.Covered grid (book g offers) (8,10,17) cube :=
  (Q.Covered.free z8_10_17_)
theorem z8_10_18_ok : Q.Covered grid (book g offers) (8,10,18) cube :=
  (Q.Covered.free z8_10_18_)
theorem z8_10_19_ok : Q.Covered grid (book g offers) (8,10,19) cube :=
  (Q.Covered.free z8_10_19_)
theorem z8_10_20_ok : Q.Covered grid (book g offers) (8,10,20) cube :=
  (Q.Covered.free z8_10_20_)
theorem z8_10_21_ok : Q.Covered grid (book g offers) (8,10,21) cube :=
  (Q.Covered.free z8_10_21_)
theorem z8_10_22_ok : Q.Covered grid (book g offers) (8,10,22) cube :=
  (Q.Covered.free z8_10_22_)
theorem z8_10_23_ok : Q.Covered grid (book g offers) (8,10,23) cube :=
  (Q.Covered.free z8_10_23_)
theorem z8_10_24_ok : Q.Covered grid (book g offers) (8,10,24) cube :=
  (Q.Covered.free z8_10_24_)
theorem z8_11_11_ok : Q.Covered grid (book g offers) (8,11,11) cube :=
  (Q.Covered.free z8_11_11_)
theorem z8_11_12_ok : Q.Covered grid (book g offers) (8,11,12) cube :=
  (Q.Covered.free z8_11_12_)
theorem z8_11_13_ok : Q.Covered grid (book g offers) (8,11,13) cube :=
  (Q.Covered.free z8_11_13_)
theorem z8_11_14_ok : Q.Covered grid (book g offers) (8,11,14) cube :=
  (Q.Covered.free z8_11_14_)
theorem z8_11_15_ok : Q.Covered grid (book g offers) (8,11,15) cube :=
  (Q.Covered.free z8_11_15_)
theorem z8_11_16_ok : Q.Covered grid (book g offers) (8,11,16) cube :=
  (Q.Covered.free z8_11_16_)
theorem z8_11_17_ok : Q.Covered grid (book g offers) (8,11,17) cube :=
  (Q.Covered.free z8_11_17_)
theorem z8_11_18_ok : Q.Covered grid (book g offers) (8,11,18) cube :=
  (Q.Covered.free z8_11_18_)
theorem z8_11_19_ok : Q.Covered grid (book g offers) (8,11,19) cube :=
  (Q.Covered.free z8_11_19_)
theorem z8_11_20_ok : Q.Covered grid (book g offers) (8,11,20) cube :=
  (Q.Covered.free z8_11_20_)
theorem z8_11_21_ok : Q.Covered grid (book g offers) (8,11,21) cube :=
  (Q.Covered.free z8_11_21_)
theorem z8_11_22_ok : Q.Covered grid (book g offers) (8,11,22) cube :=
  (Q.Covered.free z8_11_22_)
theorem z8_11_23_ok : Q.Covered grid (book g offers) (8,11,23) cube :=
  (Q.Covered.free z8_11_23_)
theorem z8_11_24_ok : Q.Covered grid (book g offers) (8,11,24) cube :=
  (Q.Covered.free z8_11_24_)
theorem z8_12_12_ok : Q.Covered grid (book g offers) (8,12,12) cube :=
  (Q.Covered.free z8_12_12_)
theorem z8_12_13_ok : Q.Covered grid (book g offers) (8,12,13) cube :=
  (Q.Covered.free z8_12_13_)
theorem z8_12_14_ok : Q.Covered grid (book g offers) (8,12,14) cube :=
  (Q.Covered.free z8_12_14_)
theorem z8_12_15_ok : Q.Covered grid (book g offers) (8,12,15) cube :=
  (Q.Covered.free z8_12_15_)
theorem z8_12_16_ok : Q.Covered grid (book g offers) (8,12,16) cube :=
  (Q.Covered.free z8_12_16_)
theorem z8_12_17_ok : Q.Covered grid (book g offers) (8,12,17) cube :=
  (Q.Covered.free z8_12_17_)
theorem z8_12_18_ok : Q.Covered grid (book g offers) (8,12,18) cube :=
  (Q.Covered.free z8_12_18_)
def keys043 : List Index := [(7,13,21),(7,13,22),(7,13,23),(7,13,24),(7,14,14),(7,14,15),(7,14,16),(7,14,17),(7,14,18),(7,14,19),(7,14,20),(7,14,21),(7,14,22),(7,14,23),(7,14,24),(7,15,15),(7,15,16),(7,15,17),(7,15,18),(7,15,19),(7,15,20),(7,15,21),(7,15,22),(7,15,23),(7,15,24),(7,16,16),(7,16,17),(7,16,18),(7,16,19),(7,16,20),(7,16,21),(7,16,22),(7,16,23),(7,16,24),(7,17,17),(7,17,18),(7,17,19),(7,17,20),(7,17,21),(7,17,22),(7,17,23),(7,17,24),(7,18,18),(7,18,19),(7,18,20),(7,18,21),(7,18,22),(7,18,23),(7,18,24),(7,19,19),(7,19,20),(7,19,21),(7,19,22),(7,19,23),(7,19,24),(7,20,20),(7,20,21),(7,20,22),(7,20,23),(7,20,24),(7,21,21),(7,21,22),(7,21,23),(7,21,24),(7,22,22),(7,22,23),(7,22,24),(7,23,23),(7,23,24),(8,8,8),(8,8,9),(8,8,10),(8,8,11),(8,8,12),(8,8,13),(8,8,14),(8,8,15),(8,8,16),(8,8,17),(8,8,18),(8,8,19),(8,8,20),(8,8,21),(8,8,22),(8,8,23),(8,8,24),(8,9,9),(8,9,10),(8,9,11),(8,9,12),(8,9,13),(8,9,14),(8,9,15),(8,9,16),(8,9,17),(8,9,18),(8,9,19),(8,9,20),(8,9,21),(8,9,22),(8,9,23),(8,9,24),(8,10,10),(8,10,11),(8,10,12),(8,10,13),(8,10,14),(8,10,15),(8,10,16),(8,10,17),(8,10,18),(8,10,19),(8,10,20),(8,10,21),(8,10,22),(8,10,23),(8,10,24),(8,11,11),(8,11,12),(8,11,13),(8,11,14),(8,11,15),(8,11,16),(8,11,17),(8,11,18),(8,11,19),(8,11,20),(8,11,21),(8,11,22),(8,11,23),(8,11,24),(8,12,12),(8,12,13),(8,12,14),(8,12,15),(8,12,16),(8,12,17),(8,12,18)]
theorem ok043 : ∀ r ∈ keys043, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z7_13_21_ok g,
  List.forall_mem_cons.mpr ⟨z7_13_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_13_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_13_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_14_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_15_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_16_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_17_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_18_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_19_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_20_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_21_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_14_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_15_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_16_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_17_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_18_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_19_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_20_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_21_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_15_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_16_16_ok g,
  List.forall_mem_cons.mpr ⟨z7_16_17_ok g,
  List.forall_mem_cons.mpr ⟨z7_16_18_ok g,
  List.forall_mem_cons.mpr ⟨z7_16_19_ok g,
  List.forall_mem_cons.mpr ⟨z7_16_20_ok g,
  List.forall_mem_cons.mpr ⟨z7_16_21_ok g,
  List.forall_mem_cons.mpr ⟨z7_16_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_16_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_16_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_17_17_ok g,
  List.forall_mem_cons.mpr ⟨z7_17_18_ok g,
  List.forall_mem_cons.mpr ⟨z7_17_19_ok g,
  List.forall_mem_cons.mpr ⟨z7_17_20_ok g,
  List.forall_mem_cons.mpr ⟨z7_17_21_ok g,
  List.forall_mem_cons.mpr ⟨z7_17_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_17_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_17_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_18_18_ok g,
  List.forall_mem_cons.mpr ⟨z7_18_19_ok g,
  List.forall_mem_cons.mpr ⟨z7_18_20_ok g,
  List.forall_mem_cons.mpr ⟨z7_18_21_ok g,
  List.forall_mem_cons.mpr ⟨z7_18_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_18_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_18_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z7_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z7_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z7_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z7_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z7_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z7_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z7_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z7_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z7_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_8_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_9_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_10_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_11_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_12_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_13_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_14_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_15_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_16_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_17_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_18_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_19_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_20_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_21_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_22_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_23_ok g,
  List.forall_mem_cons.mpr ⟨z8_8_24_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_9_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_10_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_11_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_12_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_13_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_14_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_15_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_16_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_17_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_18_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_19_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_20_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_21_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_22_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_23_ok g,
  List.forall_mem_cons.mpr ⟨z8_9_24_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_10_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_11_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_12_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_13_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_14_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_15_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_16_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_17_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_18_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_19_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_20_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_21_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_22_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_23_ok g,
  List.forall_mem_cons.mpr ⟨z8_10_24_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_11_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_12_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_13_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_14_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_15_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_16_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_17_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_18_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_19_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_20_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_21_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_22_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_23_ok g,
  List.forall_mem_cons.mpr ⟨z8_11_24_ok g,
  List.forall_mem_cons.mpr ⟨z8_12_12_ok g,
  List.forall_mem_cons.mpr ⟨z8_12_13_ok g,
  List.forall_mem_cons.mpr ⟨z8_12_14_ok g,
  List.forall_mem_cons.mpr ⟨z8_12_15_ok g,
  List.forall_mem_cons.mpr ⟨z8_12_16_ok g,
  List.forall_mem_cons.mpr ⟨z8_12_17_ok g,
  List.forall_mem_cons.mpr ⟨z8_12_18_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
