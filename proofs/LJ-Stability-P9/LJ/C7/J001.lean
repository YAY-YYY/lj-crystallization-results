import LJ.C7.Offers
import LJ.C7.F006
import LJ.C7.F007

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
theorem z0_5_16_ok : Q.Covered grid (book g offers) (0,5,16) cube :=
  (Q.Covered.free z0_5_16_)
theorem z0_5_17_ok : Q.Covered grid (book g offers) (0,5,17) cube :=
  (Q.Covered.free z0_5_17_)
theorem z0_5_18_ok : Q.Covered grid (book g offers) (0,5,18) cube :=
  (Q.Covered.free z0_5_18_)
theorem z0_5_19_ok : Q.Covered grid (book g offers) (0,5,19) cube :=
  (Q.Covered.free z0_5_19_)
theorem z0_5_20_ok : Q.Covered grid (book g offers) (0,5,20) cube :=
  (Q.Covered.free z0_5_20_)
theorem z0_5_21_ok : Q.Covered grid (book g offers) (0,5,21) cube :=
  (Q.Covered.free z0_5_21_)
theorem z0_5_22_ok : Q.Covered grid (book g offers) (0,5,22) cube :=
  (Q.Covered.free z0_5_22_)
theorem z0_5_23_ok : Q.Covered grid (book g offers) (0,5,23) cube :=
  (Q.Covered.free z0_5_23_)
theorem z0_5_24_ok : Q.Covered grid (book g offers) (0,5,24) cube :=
  (Q.Covered.free z0_5_24_)
theorem z0_6_6_ok : Q.Covered grid (book g offers) (0,6,6) cube :=
  (Q.Covered.free z0_6_6_)
theorem z0_6_7_ok : Q.Covered grid (book g offers) (0,6,7) cube :=
  (Q.Covered.free z0_6_7_)
theorem z0_6_8_ok : Q.Covered grid (book g offers) (0,6,8) cube :=
  (Q.Covered.free z0_6_8_)
theorem z0_6_9_ok : Q.Covered grid (book g offers) (0,6,9) cube :=
  (Q.Covered.free z0_6_9_)
theorem z0_6_10_ok : Q.Covered grid (book g offers) (0,6,10) cube :=
  (Q.Covered.free z0_6_10_)
theorem z0_6_11_ok : Q.Covered grid (book g offers) (0,6,11) cube :=
  (Q.Covered.free z0_6_11_)
theorem z0_6_12_ok : Q.Covered grid (book g offers) (0,6,12) cube :=
  (Q.Covered.free z0_6_12_)
theorem z0_6_13_ok : Q.Covered grid (book g offers) (0,6,13) cube :=
  (Q.Covered.free z0_6_13_)
theorem z0_6_14_ok : Q.Covered grid (book g offers) (0,6,14) cube :=
  (Q.Covered.free z0_6_14_)
theorem z0_6_15_ok : Q.Covered grid (book g offers) (0,6,15) cube :=
  (Q.Covered.free z0_6_15_)
theorem z0_6_16_ok : Q.Covered grid (book g offers) (0,6,16) cube :=
  (Q.Covered.free z0_6_16_)
theorem z0_6_17_ok : Q.Covered grid (book g offers) (0,6,17) cube :=
  (Q.Covered.free z0_6_17_)
theorem z0_6_18_ok : Q.Covered grid (book g offers) (0,6,18) cube :=
  (Q.Covered.free z0_6_18_)
theorem z0_6_19_ok : Q.Covered grid (book g offers) (0,6,19) cube :=
  (Q.Covered.free z0_6_19_)
theorem z0_6_20_ok : Q.Covered grid (book g offers) (0,6,20) cube :=
  (Q.Covered.free z0_6_20_)
theorem z0_6_21_ok : Q.Covered grid (book g offers) (0,6,21) cube :=
  (Q.Covered.free z0_6_21_)
theorem z0_6_22_ok : Q.Covered grid (book g offers) (0,6,22) cube :=
  (Q.Covered.split 2 (Q.Covered.free z0_6_22_l) (Q.Covered.free z0_6_22_r))
theorem z0_6_23_ok : Q.Covered grid (book g offers) (0,6,23) cube :=
  (Q.Covered.free z0_6_23_)
theorem z0_6_24_ok : Q.Covered grid (book g offers) (0,6,24) cube :=
  (Q.Covered.free z0_6_24_)
theorem z0_7_7_ok : Q.Covered grid (book g offers) (0,7,7) cube :=
  (Q.Covered.free z0_7_7_)
theorem z0_7_8_ok : Q.Covered grid (book g offers) (0,7,8) cube :=
  (Q.Covered.free z0_7_8_)
theorem z0_7_9_ok : Q.Covered grid (book g offers) (0,7,9) cube :=
  (Q.Covered.free z0_7_9_)
theorem z0_7_10_ok : Q.Covered grid (book g offers) (0,7,10) cube :=
  (Q.Covered.free z0_7_10_)
theorem z0_7_11_ok : Q.Covered grid (book g offers) (0,7,11) cube :=
  (Q.Covered.free z0_7_11_)
theorem z0_7_12_ok : Q.Covered grid (book g offers) (0,7,12) cube :=
  (Q.Covered.free z0_7_12_)
theorem z0_7_13_ok : Q.Covered grid (book g offers) (0,7,13) cube :=
  (Q.Covered.free z0_7_13_)
theorem z0_7_14_ok : Q.Covered grid (book g offers) (0,7,14) cube :=
  (Q.Covered.free z0_7_14_)
theorem z0_7_15_ok : Q.Covered grid (book g offers) (0,7,15) cube :=
  (Q.Covered.free z0_7_15_)
theorem z0_7_16_ok : Q.Covered grid (book g offers) (0,7,16) cube :=
  (Q.Covered.free z0_7_16_)
theorem z0_7_17_ok : Q.Covered grid (book g offers) (0,7,17) cube :=
  (Q.Covered.free z0_7_17_)
theorem z0_7_18_ok : Q.Covered grid (book g offers) (0,7,18) cube :=
  (Q.Covered.free z0_7_18_)
theorem z0_7_19_ok : Q.Covered grid (book g offers) (0,7,19) cube :=
  (Q.Covered.free z0_7_19_)
theorem z0_7_20_ok : Q.Covered grid (book g offers) (0,7,20) cube :=
  (Q.Covered.free z0_7_20_)
theorem z0_7_21_ok : Q.Covered grid (book g offers) (0,7,21) cube :=
  (Q.Covered.free z0_7_21_)
theorem z0_7_22_ok : Q.Covered grid (book g offers) (0,7,22) cube :=
  (Q.Covered.split 2 (Q.Covered.free z0_7_22_l) (Q.Covered.free z0_7_22_r))
theorem z0_7_23_ok : Q.Covered grid (book g offers) (0,7,23) cube :=
  (Q.Covered.free z0_7_23_)
theorem z0_7_24_ok : Q.Covered grid (book g offers) (0,7,24) cube :=
  (Q.Covered.free z0_7_24_)
theorem z0_8_8_ok : Q.Covered grid (book g offers) (0,8,8) cube :=
  (Q.Covered.free z0_8_8_)
theorem z0_8_9_ok : Q.Covered grid (book g offers) (0,8,9) cube :=
  (Q.Covered.free z0_8_9_)
theorem z0_8_10_ok : Q.Covered grid (book g offers) (0,8,10) cube :=
  (Q.Covered.free z0_8_10_)
theorem z0_8_11_ok : Q.Covered grid (book g offers) (0,8,11) cube :=
  (Q.Covered.free z0_8_11_)
theorem z0_8_12_ok : Q.Covered grid (book g offers) (0,8,12) cube :=
  (Q.Covered.free z0_8_12_)
theorem z0_8_13_ok : Q.Covered grid (book g offers) (0,8,13) cube :=
  (Q.Covered.free z0_8_13_)
theorem z0_8_14_ok : Q.Covered grid (book g offers) (0,8,14) cube :=
  (Q.Covered.free z0_8_14_)
theorem z0_8_15_ok : Q.Covered grid (book g offers) (0,8,15) cube :=
  (Q.Covered.free z0_8_15_)
theorem z0_8_16_ok : Q.Covered grid (book g offers) (0,8,16) cube :=
  (Q.Covered.free z0_8_16_)
theorem z0_8_17_ok : Q.Covered grid (book g offers) (0,8,17) cube :=
  (Q.Covered.free z0_8_17_)
theorem z0_8_18_ok : Q.Covered grid (book g offers) (0,8,18) cube :=
  (Q.Covered.free z0_8_18_)
theorem z0_8_19_ok : Q.Covered grid (book g offers) (0,8,19) cube :=
  (Q.Covered.free z0_8_19_)
theorem z0_8_20_ok : Q.Covered grid (book g offers) (0,8,20) cube :=
  (Q.Covered.free z0_8_20_)
theorem z0_8_21_ok : Q.Covered grid (book g offers) (0,8,21) cube :=
  (Q.Covered.free z0_8_21_)
theorem z0_8_22_ok : Q.Covered grid (book g offers) (0,8,22) cube :=
  (Q.Covered.free z0_8_22_)
theorem z0_8_23_ok : Q.Covered grid (book g offers) (0,8,23) cube :=
  (Q.Covered.free z0_8_23_)
theorem z0_8_24_ok : Q.Covered grid (book g offers) (0,8,24) cube :=
  (Q.Covered.free z0_8_24_)
theorem z0_9_9_ok : Q.Covered grid (book g offers) (0,9,9) cube :=
  (Q.Covered.free z0_9_9_)
theorem z0_9_10_ok : Q.Covered grid (book g offers) (0,9,10) cube :=
  (Q.Covered.free z0_9_10_)
theorem z0_9_11_ok : Q.Covered grid (book g offers) (0,9,11) cube :=
  (Q.Covered.free z0_9_11_)
theorem z0_9_12_ok : Q.Covered grid (book g offers) (0,9,12) cube :=
  (Q.Covered.free z0_9_12_)
theorem z0_9_13_ok : Q.Covered grid (book g offers) (0,9,13) cube :=
  (Q.Covered.free z0_9_13_)
theorem z0_9_14_ok : Q.Covered grid (book g offers) (0,9,14) cube :=
  (Q.Covered.free z0_9_14_)
theorem z0_9_15_ok : Q.Covered grid (book g offers) (0,9,15) cube :=
  (Q.Covered.free z0_9_15_)
theorem z0_9_16_ok : Q.Covered grid (book g offers) (0,9,16) cube :=
  (Q.Covered.free z0_9_16_)
theorem z0_9_17_ok : Q.Covered grid (book g offers) (0,9,17) cube :=
  (Q.Covered.free z0_9_17_)
theorem z0_9_18_ok : Q.Covered grid (book g offers) (0,9,18) cube :=
  (Q.Covered.free z0_9_18_)
theorem z0_9_19_ok : Q.Covered grid (book g offers) (0,9,19) cube :=
  (Q.Covered.free z0_9_19_)
theorem z0_9_20_ok : Q.Covered grid (book g offers) (0,9,20) cube :=
  (Q.Covered.free z0_9_20_)
theorem z0_9_21_ok : Q.Covered grid (book g offers) (0,9,21) cube :=
  (Q.Covered.free z0_9_21_)
theorem z0_9_22_ok : Q.Covered grid (book g offers) (0,9,22) cube :=
  (Q.Covered.free z0_9_22_)
theorem z0_9_23_ok : Q.Covered grid (book g offers) (0,9,23) cube :=
  (Q.Covered.free z0_9_23_)
theorem z0_9_24_ok : Q.Covered grid (book g offers) (0,9,24) cube :=
  (Q.Covered.free z0_9_24_)
theorem z0_10_10_ok : Q.Covered grid (book g offers) (0,10,10) cube :=
  (Q.Covered.free z0_10_10_)
theorem z0_10_11_ok : Q.Covered grid (book g offers) (0,10,11) cube :=
  (Q.Covered.free z0_10_11_)
theorem z0_10_12_ok : Q.Covered grid (book g offers) (0,10,12) cube :=
  (Q.Covered.free z0_10_12_)
theorem z0_10_13_ok : Q.Covered grid (book g offers) (0,10,13) cube :=
  (Q.Covered.free z0_10_13_)
theorem z0_10_14_ok : Q.Covered grid (book g offers) (0,10,14) cube :=
  (Q.Covered.free z0_10_14_)
theorem z0_10_15_ok : Q.Covered grid (book g offers) (0,10,15) cube :=
  (Q.Covered.free z0_10_15_)
theorem z0_10_16_ok : Q.Covered grid (book g offers) (0,10,16) cube :=
  (Q.Covered.free z0_10_16_)
theorem z0_10_17_ok : Q.Covered grid (book g offers) (0,10,17) cube :=
  (Q.Covered.free z0_10_17_)
theorem z0_10_18_ok : Q.Covered grid (book g offers) (0,10,18) cube :=
  (Q.Covered.free z0_10_18_)
theorem z0_10_19_ok : Q.Covered grid (book g offers) (0,10,19) cube :=
  (Q.Covered.free z0_10_19_)
theorem z0_10_20_ok : Q.Covered grid (book g offers) (0,10,20) cube :=
  (Q.Covered.free z0_10_20_)
theorem z0_10_21_ok : Q.Covered grid (book g offers) (0,10,21) cube :=
  (Q.Covered.free z0_10_21_)
theorem z0_10_22_ok : Q.Covered grid (book g offers) (0,10,22) cube :=
  (Q.Covered.free z0_10_22_)
theorem z0_10_23_ok : Q.Covered grid (book g offers) (0,10,23) cube :=
  (Q.Covered.free z0_10_23_)
theorem z0_10_24_ok : Q.Covered grid (book g offers) (0,10,24) cube :=
  (Q.Covered.free z0_10_24_)
theorem z0_11_11_ok : Q.Covered grid (book g offers) (0,11,11) cube :=
  (Q.Covered.free z0_11_11_)
theorem z0_11_12_ok : Q.Covered grid (book g offers) (0,11,12) cube :=
  (Q.Covered.free z0_11_12_)
theorem z0_11_13_ok : Q.Covered grid (book g offers) (0,11,13) cube :=
  (Q.Covered.free z0_11_13_)
theorem z0_11_14_ok : Q.Covered grid (book g offers) (0,11,14) cube :=
  (Q.Covered.free z0_11_14_)
theorem z0_11_15_ok : Q.Covered grid (book g offers) (0,11,15) cube :=
  (Q.Covered.free z0_11_15_)
theorem z0_11_16_ok : Q.Covered grid (book g offers) (0,11,16) cube :=
  (Q.Covered.free z0_11_16_)
theorem z0_11_17_ok : Q.Covered grid (book g offers) (0,11,17) cube :=
  (Q.Covered.free z0_11_17_)
theorem z0_11_18_ok : Q.Covered grid (book g offers) (0,11,18) cube :=
  (Q.Covered.free z0_11_18_)
theorem z0_11_19_ok : Q.Covered grid (book g offers) (0,11,19) cube :=
  (Q.Covered.free z0_11_19_)
theorem z0_11_20_ok : Q.Covered grid (book g offers) (0,11,20) cube :=
  (Q.Covered.free z0_11_20_)
theorem z0_11_21_ok : Q.Covered grid (book g offers) (0,11,21) cube :=
  (Q.Covered.free z0_11_21_)
theorem z0_11_22_ok : Q.Covered grid (book g offers) (0,11,22) cube :=
  (Q.Covered.free z0_11_22_)
theorem z0_11_23_ok : Q.Covered grid (book g offers) (0,11,23) cube :=
  (Q.Covered.free z0_11_23_)
theorem z0_11_24_ok : Q.Covered grid (book g offers) (0,11,24) cube :=
  (Q.Covered.free z0_11_24_)
theorem z0_12_12_ok : Q.Covered grid (book g offers) (0,12,12) cube :=
  (Q.Covered.free z0_12_12_)
theorem z0_12_13_ok : Q.Covered grid (book g offers) (0,12,13) cube :=
  (Q.Covered.free z0_12_13_)
theorem z0_12_14_ok : Q.Covered grid (book g offers) (0,12,14) cube :=
  (Q.Covered.free z0_12_14_)
theorem z0_12_15_ok : Q.Covered grid (book g offers) (0,12,15) cube :=
  (Q.Covered.free z0_12_15_)
theorem z0_12_16_ok : Q.Covered grid (book g offers) (0,12,16) cube :=
  (Q.Covered.free z0_12_16_)
theorem z0_12_17_ok : Q.Covered grid (book g offers) (0,12,17) cube :=
  (Q.Covered.free z0_12_17_)
theorem z0_12_18_ok : Q.Covered grid (book g offers) (0,12,18) cube :=
  (Q.Covered.free z0_12_18_)
theorem z0_12_19_ok : Q.Covered grid (book g offers) (0,12,19) cube :=
  (Q.Covered.free z0_12_19_)
theorem z0_12_20_ok : Q.Covered grid (book g offers) (0,12,20) cube :=
  (Q.Covered.free z0_12_20_)
theorem z0_12_21_ok : Q.Covered grid (book g offers) (0,12,21) cube :=
  (Q.Covered.free z0_12_21_)
theorem z0_12_22_ok : Q.Covered grid (book g offers) (0,12,22) cube :=
  (Q.Covered.free z0_12_22_)
theorem z0_12_23_ok : Q.Covered grid (book g offers) (0,12,23) cube :=
  (Q.Covered.free z0_12_23_)
theorem z0_12_24_ok : Q.Covered grid (book g offers) (0,12,24) cube :=
  (Q.Covered.free z0_12_24_)
theorem z0_13_13_ok : Q.Covered grid (book g offers) (0,13,13) cube :=
  (Q.Covered.free z0_13_13_)
theorem z0_13_14_ok : Q.Covered grid (book g offers) (0,13,14) cube :=
  (Q.Covered.free z0_13_14_)
theorem z0_13_15_ok : Q.Covered grid (book g offers) (0,13,15) cube :=
  (Q.Covered.free z0_13_15_)
theorem z0_13_16_ok : Q.Covered grid (book g offers) (0,13,16) cube :=
  (Q.Covered.free z0_13_16_)
theorem z0_13_17_ok : Q.Covered grid (book g offers) (0,13,17) cube :=
  (Q.Covered.free z0_13_17_)
theorem z0_13_18_ok : Q.Covered grid (book g offers) (0,13,18) cube :=
  (Q.Covered.free z0_13_18_)
theorem z0_13_19_ok : Q.Covered grid (book g offers) (0,13,19) cube :=
  (Q.Covered.free z0_13_19_)
theorem z0_13_20_ok : Q.Covered grid (book g offers) (0,13,20) cube :=
  (Q.Covered.free z0_13_20_)
theorem z0_13_21_ok : Q.Covered grid (book g offers) (0,13,21) cube :=
  (Q.Covered.free z0_13_21_)
theorem z0_13_22_ok : Q.Covered grid (book g offers) (0,13,22) cube :=
  (Q.Covered.free z0_13_22_)
theorem z0_13_23_ok : Q.Covered grid (book g offers) (0,13,23) cube :=
  (Q.Covered.free z0_13_23_)
theorem z0_13_24_ok : Q.Covered grid (book g offers) (0,13,24) cube :=
  (Q.Covered.free z0_13_24_)
theorem z0_14_14_ok : Q.Covered grid (book g offers) (0,14,14) cube :=
  (Q.Covered.free z0_14_14_)
theorem z0_14_15_ok : Q.Covered grid (book g offers) (0,14,15) cube :=
  (Q.Covered.free z0_14_15_)
theorem z0_14_16_ok : Q.Covered grid (book g offers) (0,14,16) cube :=
  (Q.Covered.free z0_14_16_)
theorem z0_14_17_ok : Q.Covered grid (book g offers) (0,14,17) cube :=
  (Q.Covered.free z0_14_17_)
theorem z0_14_18_ok : Q.Covered grid (book g offers) (0,14,18) cube :=
  (Q.Covered.free z0_14_18_)
theorem z0_14_19_ok : Q.Covered grid (book g offers) (0,14,19) cube :=
  (Q.Covered.free z0_14_19_)
theorem z0_14_20_ok : Q.Covered grid (book g offers) (0,14,20) cube :=
  (Q.Covered.free z0_14_20_)
theorem z0_14_21_ok : Q.Covered grid (book g offers) (0,14,21) cube :=
  (Q.Covered.free z0_14_21_)
theorem z0_14_22_ok : Q.Covered grid (book g offers) (0,14,22) cube :=
  (Q.Covered.free z0_14_22_)
theorem z0_14_23_ok : Q.Covered grid (book g offers) (0,14,23) cube :=
  (Q.Covered.free z0_14_23_)
theorem z0_14_24_ok : Q.Covered grid (book g offers) (0,14,24) cube :=
  (Q.Covered.free z0_14_24_)
theorem z0_15_15_ok : Q.Covered grid (book g offers) (0,15,15) cube :=
  (Q.Covered.free z0_15_15_)
theorem z0_15_16_ok : Q.Covered grid (book g offers) (0,15,16) cube :=
  (Q.Covered.free z0_15_16_)
theorem z0_15_17_ok : Q.Covered grid (book g offers) (0,15,17) cube :=
  (Q.Covered.free z0_15_17_)
theorem z0_15_18_ok : Q.Covered grid (book g offers) (0,15,18) cube :=
  (Q.Covered.free z0_15_18_)
theorem z0_15_19_ok : Q.Covered grid (book g offers) (0,15,19) cube :=
  (Q.Covered.free z0_15_19_)
theorem z0_15_20_ok : Q.Covered grid (book g offers) (0,15,20) cube :=
  (Q.Covered.free z0_15_20_)
theorem z0_15_21_ok : Q.Covered grid (book g offers) (0,15,21) cube :=
  (Q.Covered.free z0_15_21_)
theorem z0_15_22_ok : Q.Covered grid (book g offers) (0,15,22) cube :=
  (Q.Covered.free z0_15_22_)
theorem z0_15_23_ok : Q.Covered grid (book g offers) (0,15,23) cube :=
  (Q.Covered.free z0_15_23_)
theorem z0_15_24_ok : Q.Covered grid (book g offers) (0,15,24) cube :=
  (Q.Covered.free z0_15_24_)
def keys001 : List Index := [(0,5,16),(0,5,17),(0,5,18),(0,5,19),(0,5,20),(0,5,21),(0,5,22),(0,5,23),(0,5,24),(0,6,6),(0,6,7),(0,6,8),(0,6,9),(0,6,10),(0,6,11),(0,6,12),(0,6,13),(0,6,14),(0,6,15),(0,6,16),(0,6,17),(0,6,18),(0,6,19),(0,6,20),(0,6,21),(0,6,22),(0,6,23),(0,6,24),(0,7,7),(0,7,8),(0,7,9),(0,7,10),(0,7,11),(0,7,12),(0,7,13),(0,7,14),(0,7,15),(0,7,16),(0,7,17),(0,7,18),(0,7,19),(0,7,20),(0,7,21),(0,7,22),(0,7,23),(0,7,24),(0,8,8),(0,8,9),(0,8,10),(0,8,11),(0,8,12),(0,8,13),(0,8,14),(0,8,15),(0,8,16),(0,8,17),(0,8,18),(0,8,19),(0,8,20),(0,8,21),(0,8,22),(0,8,23),(0,8,24),(0,9,9),(0,9,10),(0,9,11),(0,9,12),(0,9,13),(0,9,14),(0,9,15),(0,9,16),(0,9,17),(0,9,18),(0,9,19),(0,9,20),(0,9,21),(0,9,22),(0,9,23),(0,9,24),(0,10,10),(0,10,11),(0,10,12),(0,10,13),(0,10,14),(0,10,15),(0,10,16),(0,10,17),(0,10,18),(0,10,19),(0,10,20),(0,10,21),(0,10,22),(0,10,23),(0,10,24),(0,11,11),(0,11,12),(0,11,13),(0,11,14),(0,11,15),(0,11,16),(0,11,17),(0,11,18),(0,11,19),(0,11,20),(0,11,21),(0,11,22),(0,11,23),(0,11,24),(0,12,12),(0,12,13),(0,12,14),(0,12,15),(0,12,16),(0,12,17),(0,12,18),(0,12,19),(0,12,20),(0,12,21),(0,12,22),(0,12,23),(0,12,24),(0,13,13),(0,13,14),(0,13,15),(0,13,16),(0,13,17),(0,13,18),(0,13,19),(0,13,20),(0,13,21),(0,13,22),(0,13,23),(0,13,24),(0,14,14),(0,14,15),(0,14,16),(0,14,17),(0,14,18),(0,14,19),(0,14,20),(0,14,21),(0,14,22),(0,14,23),(0,14,24),(0,15,15),(0,15,16),(0,15,17),(0,15,18),(0,15,19),(0,15,20),(0,15,21),(0,15,22),(0,15,23),(0,15,24)]
theorem ok001 : ∀ r ∈ keys001, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z0_5_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_6_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_7_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_8_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_6_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_7_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_8_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_7_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_8_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_8_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_9_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_10_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_11_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_12_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_13_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_14_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_15_24_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
