import LJ.C7.Offers
import LJ.C7.F012
import LJ.C7.F013

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
theorem z1_5_22_ok : Q.Covered grid (book g offers) (1,5,22) cube :=
  (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z1_5_22_lll) (Q.Covered.free z1_5_22_llr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z1_5_22_lrll) (Q.Covered.free z1_5_22_lrlr)) (Q.Covered.split 2 (Q.Covered.free z1_5_22_lrrl) (Q.Covered.free z1_5_22_lrrr)))) (Q.Covered.free z1_5_22_r))
theorem z1_5_23_ok : Q.Covered grid (book g offers) (1,5,23) cube :=
  (Q.Covered.free z1_5_23_)
theorem z1_5_24_ok : Q.Covered grid (book g offers) (1,5,24) cube :=
  (Q.Covered.free z1_5_24_)
theorem z1_6_6_ok : Q.Covered grid (book g offers) (1,6,6) cube :=
  (Q.Covered.free z1_6_6_)
theorem z1_6_7_ok : Q.Covered grid (book g offers) (1,6,7) cube :=
  (Q.Covered.free z1_6_7_)
theorem z1_6_8_ok : Q.Covered grid (book g offers) (1,6,8) cube :=
  (Q.Covered.free z1_6_8_)
theorem z1_6_9_ok : Q.Covered grid (book g offers) (1,6,9) cube :=
  (Q.Covered.free z1_6_9_)
theorem z1_6_10_ok : Q.Covered grid (book g offers) (1,6,10) cube :=
  (Q.Covered.free z1_6_10_)
theorem z1_6_11_ok : Q.Covered grid (book g offers) (1,6,11) cube :=
  (Q.Covered.free z1_6_11_)
theorem z1_6_12_ok : Q.Covered grid (book g offers) (1,6,12) cube :=
  (Q.Covered.free z1_6_12_)
theorem z1_6_13_ok : Q.Covered grid (book g offers) (1,6,13) cube :=
  (Q.Covered.free z1_6_13_)
theorem z1_6_14_ok : Q.Covered grid (book g offers) (1,6,14) cube :=
  (Q.Covered.free z1_6_14_)
theorem z1_6_15_ok : Q.Covered grid (book g offers) (1,6,15) cube :=
  (Q.Covered.free z1_6_15_)
theorem z1_6_16_ok : Q.Covered grid (book g offers) (1,6,16) cube :=
  (Q.Covered.free z1_6_16_)
theorem z1_6_17_ok : Q.Covered grid (book g offers) (1,6,17) cube :=
  (Q.Covered.free z1_6_17_)
theorem z1_6_18_ok : Q.Covered grid (book g offers) (1,6,18) cube :=
  (Q.Covered.free z1_6_18_)
theorem z1_6_19_ok : Q.Covered grid (book g offers) (1,6,19) cube :=
  (Q.Covered.free z1_6_19_)
theorem z1_6_20_ok : Q.Covered grid (book g offers) (1,6,20) cube :=
  (Q.Covered.free z1_6_20_)
theorem z1_6_21_ok : Q.Covered grid (book g offers) (1,6,21) cube :=
  (Q.Covered.free z1_6_21_)
theorem z1_6_22_ok : Q.Covered grid (book g offers) (1,6,22) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z1_6_22_ll) (Q.Covered.split 0 (Q.Covered.free z1_6_22_lrl) (Q.Covered.free z1_6_22_lrr))) (Q.Covered.free z1_6_22_r))
theorem z1_6_23_ok : Q.Covered grid (book g offers) (1,6,23) cube :=
  (Q.Covered.free z1_6_23_)
theorem z1_6_24_ok : Q.Covered grid (book g offers) (1,6,24) cube :=
  (Q.Covered.free z1_6_24_)
theorem z1_7_7_ok : Q.Covered grid (book g offers) (1,7,7) cube :=
  (Q.Covered.free z1_7_7_)
theorem z1_7_8_ok : Q.Covered grid (book g offers) (1,7,8) cube :=
  (Q.Covered.free z1_7_8_)
theorem z1_7_9_ok : Q.Covered grid (book g offers) (1,7,9) cube :=
  (Q.Covered.free z1_7_9_)
theorem z1_7_10_ok : Q.Covered grid (book g offers) (1,7,10) cube :=
  (Q.Covered.free z1_7_10_)
theorem z1_7_11_ok : Q.Covered grid (book g offers) (1,7,11) cube :=
  (Q.Covered.free z1_7_11_)
theorem z1_7_12_ok : Q.Covered grid (book g offers) (1,7,12) cube :=
  (Q.Covered.free z1_7_12_)
theorem z1_7_13_ok : Q.Covered grid (book g offers) (1,7,13) cube :=
  (Q.Covered.free z1_7_13_)
theorem z1_7_14_ok : Q.Covered grid (book g offers) (1,7,14) cube :=
  (Q.Covered.free z1_7_14_)
theorem z1_7_15_ok : Q.Covered grid (book g offers) (1,7,15) cube :=
  (Q.Covered.free z1_7_15_)
theorem z1_7_16_ok : Q.Covered grid (book g offers) (1,7,16) cube :=
  (Q.Covered.free z1_7_16_)
theorem z1_7_17_ok : Q.Covered grid (book g offers) (1,7,17) cube :=
  (Q.Covered.free z1_7_17_)
theorem z1_7_18_ok : Q.Covered grid (book g offers) (1,7,18) cube :=
  (Q.Covered.free z1_7_18_)
theorem z1_7_19_ok : Q.Covered grid (book g offers) (1,7,19) cube :=
  (Q.Covered.free z1_7_19_)
theorem z1_7_20_ok : Q.Covered grid (book g offers) (1,7,20) cube :=
  (Q.Covered.free z1_7_20_)
theorem z1_7_21_ok : Q.Covered grid (book g offers) (1,7,21) cube :=
  (Q.Covered.free z1_7_21_)
theorem z1_7_22_ok : Q.Covered grid (book g offers) (1,7,22) cube :=
  (Q.Covered.split 2 (Q.Covered.free z1_7_22_l) (Q.Covered.split 2 (Q.Covered.free z1_7_22_rl) (Q.Covered.free z1_7_22_rr)))
theorem z1_7_23_ok : Q.Covered grid (book g offers) (1,7,23) cube :=
  (Q.Covered.free z1_7_23_)
theorem z1_7_24_ok : Q.Covered grid (book g offers) (1,7,24) cube :=
  (Q.Covered.free z1_7_24_)
theorem z1_8_8_ok : Q.Covered grid (book g offers) (1,8,8) cube :=
  (Q.Covered.free z1_8_8_)
theorem z1_8_9_ok : Q.Covered grid (book g offers) (1,8,9) cube :=
  (Q.Covered.free z1_8_9_)
theorem z1_8_10_ok : Q.Covered grid (book g offers) (1,8,10) cube :=
  (Q.Covered.free z1_8_10_)
theorem z1_8_11_ok : Q.Covered grid (book g offers) (1,8,11) cube :=
  (Q.Covered.free z1_8_11_)
theorem z1_8_12_ok : Q.Covered grid (book g offers) (1,8,12) cube :=
  (Q.Covered.free z1_8_12_)
theorem z1_8_13_ok : Q.Covered grid (book g offers) (1,8,13) cube :=
  (Q.Covered.free z1_8_13_)
theorem z1_8_14_ok : Q.Covered grid (book g offers) (1,8,14) cube :=
  (Q.Covered.free z1_8_14_)
theorem z1_8_15_ok : Q.Covered grid (book g offers) (1,8,15) cube :=
  (Q.Covered.free z1_8_15_)
theorem z1_8_16_ok : Q.Covered grid (book g offers) (1,8,16) cube :=
  (Q.Covered.free z1_8_16_)
theorem z1_8_17_ok : Q.Covered grid (book g offers) (1,8,17) cube :=
  (Q.Covered.free z1_8_17_)
theorem z1_8_18_ok : Q.Covered grid (book g offers) (1,8,18) cube :=
  (Q.Covered.free z1_8_18_)
theorem z1_8_19_ok : Q.Covered grid (book g offers) (1,8,19) cube :=
  (Q.Covered.free z1_8_19_)
theorem z1_8_20_ok : Q.Covered grid (book g offers) (1,8,20) cube :=
  (Q.Covered.free z1_8_20_)
theorem z1_8_21_ok : Q.Covered grid (book g offers) (1,8,21) cube :=
  (Q.Covered.free z1_8_21_)
theorem z1_8_22_ok : Q.Covered grid (book g offers) (1,8,22) cube :=
  (Q.Covered.free z1_8_22_)
theorem z1_8_23_ok : Q.Covered grid (book g offers) (1,8,23) cube :=
  (Q.Covered.free z1_8_23_)
theorem z1_8_24_ok : Q.Covered grid (book g offers) (1,8,24) cube :=
  (Q.Covered.free z1_8_24_)
theorem z1_9_9_ok : Q.Covered grid (book g offers) (1,9,9) cube :=
  (Q.Covered.free z1_9_9_)
theorem z1_9_10_ok : Q.Covered grid (book g offers) (1,9,10) cube :=
  (Q.Covered.free z1_9_10_)
theorem z1_9_11_ok : Q.Covered grid (book g offers) (1,9,11) cube :=
  (Q.Covered.free z1_9_11_)
theorem z1_9_12_ok : Q.Covered grid (book g offers) (1,9,12) cube :=
  (Q.Covered.free z1_9_12_)
theorem z1_9_13_ok : Q.Covered grid (book g offers) (1,9,13) cube :=
  (Q.Covered.free z1_9_13_)
theorem z1_9_14_ok : Q.Covered grid (book g offers) (1,9,14) cube :=
  (Q.Covered.free z1_9_14_)
theorem z1_9_15_ok : Q.Covered grid (book g offers) (1,9,15) cube :=
  (Q.Covered.free z1_9_15_)
theorem z1_9_16_ok : Q.Covered grid (book g offers) (1,9,16) cube :=
  (Q.Covered.free z1_9_16_)
theorem z1_9_17_ok : Q.Covered grid (book g offers) (1,9,17) cube :=
  (Q.Covered.free z1_9_17_)
theorem z1_9_18_ok : Q.Covered grid (book g offers) (1,9,18) cube :=
  (Q.Covered.free z1_9_18_)
theorem z1_9_19_ok : Q.Covered grid (book g offers) (1,9,19) cube :=
  (Q.Covered.free z1_9_19_)
theorem z1_9_20_ok : Q.Covered grid (book g offers) (1,9,20) cube :=
  (Q.Covered.free z1_9_20_)
theorem z1_9_21_ok : Q.Covered grid (book g offers) (1,9,21) cube :=
  (Q.Covered.free z1_9_21_)
theorem z1_9_22_ok : Q.Covered grid (book g offers) (1,9,22) cube :=
  (Q.Covered.free z1_9_22_)
theorem z1_9_23_ok : Q.Covered grid (book g offers) (1,9,23) cube :=
  (Q.Covered.free z1_9_23_)
theorem z1_9_24_ok : Q.Covered grid (book g offers) (1,9,24) cube :=
  (Q.Covered.free z1_9_24_)
theorem z1_10_10_ok : Q.Covered grid (book g offers) (1,10,10) cube :=
  (Q.Covered.free z1_10_10_)
theorem z1_10_11_ok : Q.Covered grid (book g offers) (1,10,11) cube :=
  (Q.Covered.free z1_10_11_)
theorem z1_10_12_ok : Q.Covered grid (book g offers) (1,10,12) cube :=
  (Q.Covered.free z1_10_12_)
theorem z1_10_13_ok : Q.Covered grid (book g offers) (1,10,13) cube :=
  (Q.Covered.free z1_10_13_)
theorem z1_10_14_ok : Q.Covered grid (book g offers) (1,10,14) cube :=
  (Q.Covered.free z1_10_14_)
theorem z1_10_15_ok : Q.Covered grid (book g offers) (1,10,15) cube :=
  (Q.Covered.free z1_10_15_)
theorem z1_10_16_ok : Q.Covered grid (book g offers) (1,10,16) cube :=
  (Q.Covered.free z1_10_16_)
theorem z1_10_17_ok : Q.Covered grid (book g offers) (1,10,17) cube :=
  (Q.Covered.free z1_10_17_)
theorem z1_10_18_ok : Q.Covered grid (book g offers) (1,10,18) cube :=
  (Q.Covered.free z1_10_18_)
theorem z1_10_19_ok : Q.Covered grid (book g offers) (1,10,19) cube :=
  (Q.Covered.free z1_10_19_)
theorem z1_10_20_ok : Q.Covered grid (book g offers) (1,10,20) cube :=
  (Q.Covered.free z1_10_20_)
theorem z1_10_21_ok : Q.Covered grid (book g offers) (1,10,21) cube :=
  (Q.Covered.free z1_10_21_)
theorem z1_10_22_ok : Q.Covered grid (book g offers) (1,10,22) cube :=
  (Q.Covered.free z1_10_22_)
theorem z1_10_23_ok : Q.Covered grid (book g offers) (1,10,23) cube :=
  (Q.Covered.free z1_10_23_)
theorem z1_10_24_ok : Q.Covered grid (book g offers) (1,10,24) cube :=
  (Q.Covered.free z1_10_24_)
theorem z1_11_11_ok : Q.Covered grid (book g offers) (1,11,11) cube :=
  (Q.Covered.free z1_11_11_)
theorem z1_11_12_ok : Q.Covered grid (book g offers) (1,11,12) cube :=
  (Q.Covered.free z1_11_12_)
theorem z1_11_13_ok : Q.Covered grid (book g offers) (1,11,13) cube :=
  (Q.Covered.free z1_11_13_)
theorem z1_11_14_ok : Q.Covered grid (book g offers) (1,11,14) cube :=
  (Q.Covered.free z1_11_14_)
theorem z1_11_15_ok : Q.Covered grid (book g offers) (1,11,15) cube :=
  (Q.Covered.free z1_11_15_)
theorem z1_11_16_ok : Q.Covered grid (book g offers) (1,11,16) cube :=
  (Q.Covered.free z1_11_16_)
theorem z1_11_17_ok : Q.Covered grid (book g offers) (1,11,17) cube :=
  (Q.Covered.free z1_11_17_)
theorem z1_11_18_ok : Q.Covered grid (book g offers) (1,11,18) cube :=
  (Q.Covered.free z1_11_18_)
theorem z1_11_19_ok : Q.Covered grid (book g offers) (1,11,19) cube :=
  (Q.Covered.free z1_11_19_)
theorem z1_11_20_ok : Q.Covered grid (book g offers) (1,11,20) cube :=
  (Q.Covered.free z1_11_20_)
theorem z1_11_21_ok : Q.Covered grid (book g offers) (1,11,21) cube :=
  (Q.Covered.free z1_11_21_)
theorem z1_11_22_ok : Q.Covered grid (book g offers) (1,11,22) cube :=
  (Q.Covered.free z1_11_22_)
theorem z1_11_23_ok : Q.Covered grid (book g offers) (1,11,23) cube :=
  (Q.Covered.free z1_11_23_)
theorem z1_11_24_ok : Q.Covered grid (book g offers) (1,11,24) cube :=
  (Q.Covered.free z1_11_24_)
theorem z1_12_12_ok : Q.Covered grid (book g offers) (1,12,12) cube :=
  (Q.Covered.free z1_12_12_)
theorem z1_12_13_ok : Q.Covered grid (book g offers) (1,12,13) cube :=
  (Q.Covered.free z1_12_13_)
theorem z1_12_14_ok : Q.Covered grid (book g offers) (1,12,14) cube :=
  (Q.Covered.free z1_12_14_)
theorem z1_12_15_ok : Q.Covered grid (book g offers) (1,12,15) cube :=
  (Q.Covered.free z1_12_15_)
theorem z1_12_16_ok : Q.Covered grid (book g offers) (1,12,16) cube :=
  (Q.Covered.free z1_12_16_)
theorem z1_12_17_ok : Q.Covered grid (book g offers) (1,12,17) cube :=
  (Q.Covered.free z1_12_17_)
theorem z1_12_18_ok : Q.Covered grid (book g offers) (1,12,18) cube :=
  (Q.Covered.free z1_12_18_)
theorem z1_12_19_ok : Q.Covered grid (book g offers) (1,12,19) cube :=
  (Q.Covered.free z1_12_19_)
theorem z1_12_20_ok : Q.Covered grid (book g offers) (1,12,20) cube :=
  (Q.Covered.free z1_12_20_)
theorem z1_12_21_ok : Q.Covered grid (book g offers) (1,12,21) cube :=
  (Q.Covered.free z1_12_21_)
theorem z1_12_22_ok : Q.Covered grid (book g offers) (1,12,22) cube :=
  (Q.Covered.free z1_12_22_)
theorem z1_12_23_ok : Q.Covered grid (book g offers) (1,12,23) cube :=
  (Q.Covered.free z1_12_23_)
theorem z1_12_24_ok : Q.Covered grid (book g offers) (1,12,24) cube :=
  (Q.Covered.free z1_12_24_)
theorem z1_13_13_ok : Q.Covered grid (book g offers) (1,13,13) cube :=
  (Q.Covered.free z1_13_13_)
theorem z1_13_14_ok : Q.Covered grid (book g offers) (1,13,14) cube :=
  (Q.Covered.free z1_13_14_)
theorem z1_13_15_ok : Q.Covered grid (book g offers) (1,13,15) cube :=
  (Q.Covered.free z1_13_15_)
theorem z1_13_16_ok : Q.Covered grid (book g offers) (1,13,16) cube :=
  (Q.Covered.free z1_13_16_)
theorem z1_13_17_ok : Q.Covered grid (book g offers) (1,13,17) cube :=
  (Q.Covered.free z1_13_17_)
theorem z1_13_18_ok : Q.Covered grid (book g offers) (1,13,18) cube :=
  (Q.Covered.free z1_13_18_)
theorem z1_13_19_ok : Q.Covered grid (book g offers) (1,13,19) cube :=
  (Q.Covered.free z1_13_19_)
theorem z1_13_20_ok : Q.Covered grid (book g offers) (1,13,20) cube :=
  (Q.Covered.free z1_13_20_)
theorem z1_13_21_ok : Q.Covered grid (book g offers) (1,13,21) cube :=
  (Q.Covered.free z1_13_21_)
theorem z1_13_22_ok : Q.Covered grid (book g offers) (1,13,22) cube :=
  (Q.Covered.free z1_13_22_)
theorem z1_13_23_ok : Q.Covered grid (book g offers) (1,13,23) cube :=
  (Q.Covered.free z1_13_23_)
theorem z1_13_24_ok : Q.Covered grid (book g offers) (1,13,24) cube :=
  (Q.Covered.free z1_13_24_)
theorem z1_14_14_ok : Q.Covered grid (book g offers) (1,14,14) cube :=
  (Q.Covered.free z1_14_14_)
theorem z1_14_15_ok : Q.Covered grid (book g offers) (1,14,15) cube :=
  (Q.Covered.free z1_14_15_)
theorem z1_14_16_ok : Q.Covered grid (book g offers) (1,14,16) cube :=
  (Q.Covered.free z1_14_16_)
theorem z1_14_17_ok : Q.Covered grid (book g offers) (1,14,17) cube :=
  (Q.Covered.free z1_14_17_)
theorem z1_14_18_ok : Q.Covered grid (book g offers) (1,14,18) cube :=
  (Q.Covered.free z1_14_18_)
theorem z1_14_19_ok : Q.Covered grid (book g offers) (1,14,19) cube :=
  (Q.Covered.free z1_14_19_)
theorem z1_14_20_ok : Q.Covered grid (book g offers) (1,14,20) cube :=
  (Q.Covered.free z1_14_20_)
theorem z1_14_21_ok : Q.Covered grid (book g offers) (1,14,21) cube :=
  (Q.Covered.free z1_14_21_)
theorem z1_14_22_ok : Q.Covered grid (book g offers) (1,14,22) cube :=
  (Q.Covered.free z1_14_22_)
theorem z1_14_23_ok : Q.Covered grid (book g offers) (1,14,23) cube :=
  (Q.Covered.free z1_14_23_)
theorem z1_14_24_ok : Q.Covered grid (book g offers) (1,14,24) cube :=
  (Q.Covered.free z1_14_24_)
theorem z1_15_15_ok : Q.Covered grid (book g offers) (1,15,15) cube :=
  (Q.Covered.free z1_15_15_)
theorem z1_15_16_ok : Q.Covered grid (book g offers) (1,15,16) cube :=
  (Q.Covered.free z1_15_16_)
theorem z1_15_17_ok : Q.Covered grid (book g offers) (1,15,17) cube :=
  (Q.Covered.free z1_15_17_)
theorem z1_15_18_ok : Q.Covered grid (book g offers) (1,15,18) cube :=
  (Q.Covered.free z1_15_18_)
theorem z1_15_19_ok : Q.Covered grid (book g offers) (1,15,19) cube :=
  (Q.Covered.free z1_15_19_)
theorem z1_15_20_ok : Q.Covered grid (book g offers) (1,15,20) cube :=
  (Q.Covered.free z1_15_20_)
theorem z1_15_21_ok : Q.Covered grid (book g offers) (1,15,21) cube :=
  (Q.Covered.free z1_15_21_)
def keys003 : List Index := [(1,5,22),(1,5,23),(1,5,24),(1,6,6),(1,6,7),(1,6,8),(1,6,9),(1,6,10),(1,6,11),(1,6,12),(1,6,13),(1,6,14),(1,6,15),(1,6,16),(1,6,17),(1,6,18),(1,6,19),(1,6,20),(1,6,21),(1,6,22),(1,6,23),(1,6,24),(1,7,7),(1,7,8),(1,7,9),(1,7,10),(1,7,11),(1,7,12),(1,7,13),(1,7,14),(1,7,15),(1,7,16),(1,7,17),(1,7,18),(1,7,19),(1,7,20),(1,7,21),(1,7,22),(1,7,23),(1,7,24),(1,8,8),(1,8,9),(1,8,10),(1,8,11),(1,8,12),(1,8,13),(1,8,14),(1,8,15),(1,8,16),(1,8,17),(1,8,18),(1,8,19),(1,8,20),(1,8,21),(1,8,22),(1,8,23),(1,8,24),(1,9,9),(1,9,10),(1,9,11),(1,9,12),(1,9,13),(1,9,14),(1,9,15),(1,9,16),(1,9,17),(1,9,18),(1,9,19),(1,9,20),(1,9,21),(1,9,22),(1,9,23),(1,9,24),(1,10,10),(1,10,11),(1,10,12),(1,10,13),(1,10,14),(1,10,15),(1,10,16),(1,10,17),(1,10,18),(1,10,19),(1,10,20),(1,10,21),(1,10,22),(1,10,23),(1,10,24),(1,11,11),(1,11,12),(1,11,13),(1,11,14),(1,11,15),(1,11,16),(1,11,17),(1,11,18),(1,11,19),(1,11,20),(1,11,21),(1,11,22),(1,11,23),(1,11,24),(1,12,12),(1,12,13),(1,12,14),(1,12,15),(1,12,16),(1,12,17),(1,12,18),(1,12,19),(1,12,20),(1,12,21),(1,12,22),(1,12,23),(1,12,24),(1,13,13),(1,13,14),(1,13,15),(1,13,16),(1,13,17),(1,13,18),(1,13,19),(1,13,20),(1,13,21),(1,13,22),(1,13,23),(1,13,24),(1,14,14),(1,14,15),(1,14,16),(1,14,17),(1,14,18),(1,14,19),(1,14,20),(1,14,21),(1,14,22),(1,14,23),(1,14,24),(1,15,15),(1,15,16),(1,15,17),(1,15,18),(1,15,19),(1,15,20),(1,15,21)]
theorem ok003 : ∀ r ∈ keys003, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z1_5_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_5_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_5_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_6_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_7_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_8_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_9_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_10_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_11_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_12_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_13_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_14_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_21_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_6_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_7_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_8_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_9_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_10_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_11_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_12_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_13_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_14_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_21_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_7_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_8_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_9_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_10_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_11_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_12_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_13_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_14_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_21_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_8_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_9_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_10_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_11_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_12_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_13_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_14_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_21_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_9_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_10_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_11_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_12_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_13_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_14_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_21_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_10_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_11_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_12_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_13_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_14_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_21_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_11_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_12_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_13_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_14_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_21_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_12_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_13_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_14_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_21_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_13_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_14_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_21_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_22_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_23_ok g,
  List.forall_mem_cons.mpr ⟨z1_14_24_ok g,
  List.forall_mem_cons.mpr ⟨z1_15_15_ok g,
  List.forall_mem_cons.mpr ⟨z1_15_16_ok g,
  List.forall_mem_cons.mpr ⟨z1_15_17_ok g,
  List.forall_mem_cons.mpr ⟨z1_15_18_ok g,
  List.forall_mem_cons.mpr ⟨z1_15_19_ok g,
  List.forall_mem_cons.mpr ⟨z1_15_20_ok g,
  List.forall_mem_cons.mpr ⟨z1_15_21_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
