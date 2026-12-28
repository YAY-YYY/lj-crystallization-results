import LJ.C7.Offers
import LJ.C7.F000
import LJ.C7.F001
import LJ.C7.F002
import LJ.C7.F003
import LJ.C7.F004
import LJ.C7.F005

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
theorem z0_0_0_ok : Q.Covered grid (book g offers) (0,0,0) cube :=
  (Q.Covered.free z0_0_0_)
theorem z0_0_1_ok : Q.Covered grid (book g offers) (0,0,1) cube :=
  (Q.Covered.free z0_0_1_)
theorem z0_0_2_ok : Q.Covered grid (book g offers) (0,0,2) cube :=
  (Q.Covered.free z0_0_2_)
theorem z0_0_3_ok : Q.Covered grid (book g offers) (0,0,3) cube :=
  (Q.Covered.free z0_0_3_)
theorem z0_0_4_ok : Q.Covered grid (book g offers) (0,0,4) cube :=
  (Q.Covered.free z0_0_4_)
theorem z0_0_5_ok : Q.Covered grid (book g offers) (0,0,5) cube :=
  (Q.Covered.free z0_0_5_)
theorem z0_0_6_ok : Q.Covered grid (book g offers) (0,0,6) cube :=
  (Q.Covered.free z0_0_6_)
theorem z0_0_7_ok : Q.Covered grid (book g offers) (0,0,7) cube :=
  (Q.Covered.free z0_0_7_)
theorem z0_0_8_ok : Q.Covered grid (book g offers) (0,0,8) cube :=
  (Q.Covered.free z0_0_8_)
theorem z0_0_9_ok : Q.Covered grid (book g offers) (0,0,9) cube :=
  (Q.Covered.free z0_0_9_)
theorem z0_0_10_ok : Q.Covered grid (book g offers) (0,0,10) cube :=
  (Q.Covered.free z0_0_10_)
theorem z0_0_11_ok : Q.Covered grid (book g offers) (0,0,11) cube :=
  (Q.Covered.free z0_0_11_)
theorem z0_0_12_ok : Q.Covered grid (book g offers) (0,0,12) cube :=
  (Q.Covered.free z0_0_12_)
theorem z0_0_13_ok : Q.Covered grid (book g offers) (0,0,13) cube :=
  (Q.Covered.free z0_0_13_)
theorem z0_0_14_ok : Q.Covered grid (book g offers) (0,0,14) cube :=
  (Q.Covered.free z0_0_14_)
theorem z0_0_15_ok : Q.Covered grid (book g offers) (0,0,15) cube :=
  (Q.Covered.free z0_0_15_)
theorem z0_0_16_ok : Q.Covered grid (book g offers) (0,0,16) cube :=
  (Q.Covered.free z0_0_16_)
theorem z0_0_17_ok : Q.Covered grid (book g offers) (0,0,17) cube :=
  (Q.Covered.free z0_0_17_)
def z0_0_18_llrrlrrlrrc : List Claim := [⟨18,⟨2581444800,2598771200,-644411627378934514229139,271802210884183704360000,22989482500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_llrrlrrlrrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) z0_0_18_llrrlrrlrrb z0_0_18_llrrlrrlrrc = true := by decide +kernel
def z0_0_18_lrlrrlrrlrc : List Claim := [⟨18,⟨2581444800,2598771200,-644411627378934514229139,271802210884183704360000,22989482500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_lrlrrlrrlrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) z0_0_18_lrlrrlrrlrb z0_0_18_lrlrrlrrlrc = true := by decide +kernel
def z0_0_18_rlrllrllrlc : List Claim := [⟨18,⟨2598771200,2616097600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rlrllrllrlh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) z0_0_18_rlrllrllrlb z0_0_18_rlrllrllrlc = true := by decide +kernel
def z0_0_18_rlrllrlrrrc : List Claim := [⟨18,⟨2616097600,2633424000,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rlrllrlrrrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) z0_0_18_rlrllrlrrrb z0_0_18_rlrllrlrrrc = true := by decide +kernel
def z0_0_18_rlrllrrc : List Claim := [⟨18,⟨329178000,333509600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rlrllrrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) z0_0_18_rlrllrrb z0_0_18_rlrllrrc = true := by decide +kernel
def z0_0_18_rlrlrrrlrlc : List Claim := [⟨18,⟨2633424000,2650750400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rlrlrrrlrlh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) z0_0_18_rlrlrrrlrlb z0_0_18_rlrlrrrlrlc = true := by decide +kernel
def z0_0_18_rlrlrrrlrrc : List Claim := [⟨18,⟨2650750400,2668076800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rlrlrrrlrrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) z0_0_18_rlrlrrrlrrb z0_0_18_rlrlrrrlrrc = true := by decide +kernel
def z0_0_18_rlrrrrlrc : List Claim := [⟨18,⟨667019200,675682400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rlrrrrlrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.right) z0_0_18_rlrrrrlrb z0_0_18_rlrrrrlrc = true := by decide +kernel
def z0_0_18_rrllrllrllc : List Claim := [⟨18,⟨2598771200,2616097600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrllrllrllh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) z0_0_18_rrllrllrllb z0_0_18_rrllrllrllc = true := by decide +kernel
def z0_0_18_rrllrllrrrc : List Claim := [⟨18,⟨2616097600,2633424000,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrllrllrrrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) z0_0_18_rrllrllrrrb z0_0_18_rrllrllrrrc = true := by decide +kernel
def z0_0_18_rrllrlrc : List Claim := [⟨18,⟨329178000,333509600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrllrlrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) z0_0_18_rrllrlrb z0_0_18_rrllrlrc = true := by decide +kernel
def z0_0_18_rrllrrrrllc : List Claim := [⟨18,⟨2633424000,2650750400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrllrrrrllh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) z0_0_18_rrllrrrrllb z0_0_18_rrllrrrrllc = true := by decide +kernel
def z0_0_18_rrllrrrrlrc : List Claim := [⟨18,⟨2650750400,2668076800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrllrrrrlrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) z0_0_18_rrllrrrrlrb z0_0_18_rrllrrrrlrc = true := by decide +kernel
def z0_0_18_rrlrrrlrrc : List Claim := [⟨18,⟨1334038400,1351364800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrlrrrlrrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) z0_0_18_rrlrrrlrrb z0_0_18_rrlrrrlrrc = true := by decide +kernel
def z0_0_18_rrrrlrrlc : List Claim := [⟨18,⟨675682400,684345600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrrrlrrlh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) z0_0_18_rrrrlrrlb z0_0_18_rrrrlrrlc = true := by decide +kernel
def z0_0_18_rrrrlrrrc : List Claim := [⟨18,⟨675682400,684345600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrrrlrrrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.right) z0_0_18_rrrrlrrrb z0_0_18_rrrrlrrrc = true := by decide +kernel
def z0_0_18_rrrrrlrrlc : List Claim := [⟨18,⟨1351364800,1368691200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrrrrlrrlh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) z0_0_18_rrrrrlrrlb z0_0_18_rrrrrlrrlc = true := by decide +kernel
def z0_0_18_rrrrrlrrrc : List Claim := [⟨18,⟨1351364800,1368691200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_0_18_rrrrrlrrrh : LJ.Edge.check grid offers (0,0,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) z0_0_18_rrrrrlrrrb z0_0_18_rrrrrlrrrc = true := by decide +kernel
theorem z0_0_18_ok : Q.Covered grid (book g offers) (0,0,18) cube :=
  (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_0_18_lll) (Q.Covered.split 2 (Q.Covered.free z0_0_18_llrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_0_18_llrrll) (Q.Covered.split 2 (Q.Covered.free z0_0_18_llrrlrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_0_18_llrrlrrll) (Q.Covered.split 2 (Q.Covered.free z0_0_18_llrrlrrlrl) (Q.Covered.charge z0_0_18_llrrlrrlrr (funded g offers_ready z0_0_18_llrrlrrlrrc z0_0_18_llrrlrrlrrh)))) (Q.Covered.free z0_0_18_llrrlrrr)))) (Q.Covered.free z0_0_18_llrrr)))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_0_18_lrll) (Q.Covered.split 0 (Q.Covered.free z0_0_18_lrlrl) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_0_18_lrlrrll) (Q.Covered.split 0 (Q.Covered.free z0_0_18_lrlrrlrl) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_0_18_lrlrrlrrll) (Q.Covered.charge z0_0_18_lrlrrlrrlr (funded g offers_ready z0_0_18_lrlrrlrrlrc z0_0_18_lrlrrlrrlrh))) (Q.Covered.free z0_0_18_lrlrrlrrr)))) (Q.Covered.free z0_0_18_lrlrrr)))) (Q.Covered.free z0_0_18_lrr))) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_0_18_rll) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_0_18_rlrlll) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_0_18_rlrllrlll) (Q.Covered.split 2 (Q.Covered.charge z0_0_18_rlrllrllrl (funded g offers_ready z0_0_18_rlrllrllrlc z0_0_18_rlrllrllrlh)) (Q.Covered.free z0_0_18_rlrllrllrr))) (Q.Covered.split 1 (Q.Covered.free z0_0_18_rlrllrlrl) (Q.Covered.split 2 (Q.Covered.free z0_0_18_rlrllrlrrl) (Q.Covered.charge z0_0_18_rlrllrlrrr (funded g offers_ready z0_0_18_rlrllrlrrrc z0_0_18_rlrllrlrrrh))))) (Q.Covered.charge z0_0_18_rlrllrr (funded g offers_ready z0_0_18_rlrllrrc z0_0_18_rlrllrrh)))) (Q.Covered.split 1 (Q.Covered.free z0_0_18_rlrlrl) (Q.Covered.split 2 (Q.Covered.free z0_0_18_rlrlrrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_0_18_rlrlrrrll) (Q.Covered.split 2 (Q.Covered.charge z0_0_18_rlrlrrrlrl (funded g offers_ready z0_0_18_rlrlrrrlrlc z0_0_18_rlrlrrrlrlh)) (Q.Covered.charge z0_0_18_rlrlrrrlrr (funded g offers_ready z0_0_18_rlrlrrrlrrc z0_0_18_rlrlrrrlrrh)))) (Q.Covered.free z0_0_18_rlrlrrrr))))) (Q.Covered.split 0 (Q.Covered.free z0_0_18_rlrrl) (Q.Covered.split 1 (Q.Covered.free z0_0_18_rlrrrl) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_0_18_rlrrrrll) (Q.Covered.charge z0_0_18_rlrrrrlr (funded g offers_ready z0_0_18_rlrrrrlrc z0_0_18_rlrrrrlrh))) (Q.Covered.free z0_0_18_rlrrrrr)))))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_0_18_rrlll) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_0_18_rrllrlll) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z0_0_18_rrllrllrll (funded g offers_ready z0_0_18_rrllrllrllc z0_0_18_rrllrllrllh)) (Q.Covered.free z0_0_18_rrllrllrlr)) (Q.Covered.split 2 (Q.Covered.free z0_0_18_rrllrllrrl) (Q.Covered.charge z0_0_18_rrllrllrrr (funded g offers_ready z0_0_18_rrllrllrrrc z0_0_18_rrllrllrrrh))))) (Q.Covered.charge z0_0_18_rrllrlr (funded g offers_ready z0_0_18_rrllrlrc z0_0_18_rrllrlrh))) (Q.Covered.split 2 (Q.Covered.free z0_0_18_rrllrrl) (Q.Covered.split 0 (Q.Covered.free z0_0_18_rrllrrrl) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z0_0_18_rrllrrrrll (funded g offers_ready z0_0_18_rrllrrrrllc z0_0_18_rrllrrrrllh)) (Q.Covered.charge z0_0_18_rrllrrrrlr (funded g offers_ready z0_0_18_rrllrrrrlrc z0_0_18_rrllrrrrlrh))) (Q.Covered.free z0_0_18_rrllrrrrr)))))) (Q.Covered.split 0 (Q.Covered.free z0_0_18_rrlrl) (Q.Covered.split 1 (Q.Covered.free z0_0_18_rrlrrl) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_0_18_rrlrrrll) (Q.Covered.split 1 (Q.Covered.free z0_0_18_rrlrrrlrl) (Q.Covered.charge z0_0_18_rrlrrrlrr (funded g offers_ready z0_0_18_rrlrrrlrrc z0_0_18_rrlrrrlrrh)))) (Q.Covered.free z0_0_18_rrlrrrr))))) (Q.Covered.split 2 (Q.Covered.free z0_0_18_rrrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_0_18_rrrrll) (Q.Covered.split 2 (Q.Covered.free z0_0_18_rrrrlrl) (Q.Covered.split 0 (Q.Covered.charge z0_0_18_rrrrlrrl (funded g offers_ready z0_0_18_rrrrlrrlc z0_0_18_rrrrlrrlh)) (Q.Covered.charge z0_0_18_rrrrlrrr (funded g offers_ready z0_0_18_rrrrlrrrc z0_0_18_rrrrlrrrh))))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_0_18_rrrrrll) (Q.Covered.split 0 (Q.Covered.free z0_0_18_rrrrrlrl) (Q.Covered.split 1 (Q.Covered.charge z0_0_18_rrrrrlrrl (funded g offers_ready z0_0_18_rrrrrlrrlc z0_0_18_rrrrrlrrlh)) (Q.Covered.charge z0_0_18_rrrrrlrrr (funded g offers_ready z0_0_18_rrrrrlrrrc z0_0_18_rrrrrlrrrh))))) (Q.Covered.free z0_0_18_rrrrrr)))))))
theorem z0_0_19_ok : Q.Covered grid (book g offers) (0,0,19) cube :=
  (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_0_19_ll) (Q.Covered.split 1 (Q.Covered.free z0_0_19_lrl) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_0_19_lrrll) (Q.Covered.split 1 (Q.Covered.free z0_0_19_lrrlrl) (Q.Covered.free z0_0_19_lrrlrr))) (Q.Covered.free z0_0_19_lrrr)))) (Q.Covered.free z0_0_19_r))
theorem z0_0_20_ok : Q.Covered grid (book g offers) (0,0,20) cube :=
  (Q.Covered.free z0_0_20_)
theorem z0_0_21_ok : Q.Covered grid (book g offers) (0,0,21) cube :=
  (Q.Covered.free z0_0_21_)
theorem z0_0_22_ok : Q.Covered grid (book g offers) (0,0,22) cube :=
  (Q.Covered.free z0_0_22_)
theorem z0_0_23_ok : Q.Covered grid (book g offers) (0,0,23) cube :=
  (Q.Covered.free z0_0_23_)
theorem z0_0_24_ok : Q.Covered grid (book g offers) (0,0,24) cube :=
  (Q.Covered.free z0_0_24_)
theorem z0_1_1_ok : Q.Covered grid (book g offers) (0,1,1) cube :=
  (Q.Covered.free z0_1_1_)
theorem z0_1_2_ok : Q.Covered grid (book g offers) (0,1,2) cube :=
  (Q.Covered.free z0_1_2_)
theorem z0_1_3_ok : Q.Covered grid (book g offers) (0,1,3) cube :=
  (Q.Covered.free z0_1_3_)
theorem z0_1_4_ok : Q.Covered grid (book g offers) (0,1,4) cube :=
  (Q.Covered.free z0_1_4_)
theorem z0_1_5_ok : Q.Covered grid (book g offers) (0,1,5) cube :=
  (Q.Covered.free z0_1_5_)
theorem z0_1_6_ok : Q.Covered grid (book g offers) (0,1,6) cube :=
  (Q.Covered.free z0_1_6_)
theorem z0_1_7_ok : Q.Covered grid (book g offers) (0,1,7) cube :=
  (Q.Covered.free z0_1_7_)
theorem z0_1_8_ok : Q.Covered grid (book g offers) (0,1,8) cube :=
  (Q.Covered.free z0_1_8_)
theorem z0_1_9_ok : Q.Covered grid (book g offers) (0,1,9) cube :=
  (Q.Covered.free z0_1_9_)
theorem z0_1_10_ok : Q.Covered grid (book g offers) (0,1,10) cube :=
  (Q.Covered.free z0_1_10_)
theorem z0_1_11_ok : Q.Covered grid (book g offers) (0,1,11) cube :=
  (Q.Covered.free z0_1_11_)
theorem z0_1_12_ok : Q.Covered grid (book g offers) (0,1,12) cube :=
  (Q.Covered.free z0_1_12_)
theorem z0_1_13_ok : Q.Covered grid (book g offers) (0,1,13) cube :=
  (Q.Covered.free z0_1_13_)
theorem z0_1_14_ok : Q.Covered grid (book g offers) (0,1,14) cube :=
  (Q.Covered.free z0_1_14_)
theorem z0_1_15_ok : Q.Covered grid (book g offers) (0,1,15) cube :=
  (Q.Covered.free z0_1_15_)
theorem z0_1_16_ok : Q.Covered grid (book g offers) (0,1,16) cube :=
  (Q.Covered.free z0_1_16_)
theorem z0_1_17_ok : Q.Covered grid (book g offers) (0,1,17) cube :=
  (Q.Covered.free z0_1_17_)
def z0_1_18_lllrllrllc : List Claim := [⟨18,⟨1282059200,1299385600,-736474770485046768038031,308078070236734228200000,22989482500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_lllrllrllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) z0_1_18_lllrllrllb z0_1_18_lllrllrllc = true := by decide +kernel
def z0_1_18_rllllllllllc : List Claim := [⟨18,⟨5197542400,5232195200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllllllllllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) z0_1_18_rllllllllllb z0_1_18_rllllllllllc = true := by decide +kernel
def z0_1_18_rlllllllllrc : List Claim := [⟨18,⟨5197542400,5232195200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlllllllllrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) z0_1_18_rlllllllllrb z0_1_18_rlllllllllrc = true := by decide +kernel
def z0_1_18_rllllllllrc : List Claim := [⟨18,⟨2616097600,2633424000,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllllllllrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) z0_1_18_rllllllllrb z0_1_18_rllllllllrc = true := by decide +kernel
def z0_1_18_rlllllllrlc : List Claim := [⟨18,⟨2598771200,2616097600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlllllllrlh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) z0_1_18_rlllllllrlb z0_1_18_rlllllllrlc = true := by decide +kernel
def z0_1_18_rlllllllrrc : List Claim := [⟨18,⟨2616097600,2633424000,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlllllllrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) z0_1_18_rlllllllrrb z0_1_18_rlllllllrrc = true := by decide +kernel
def z0_1_18_rllllllrlrc : List Claim := [⟨18,⟨2616097600,2633424000,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllllllrlrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) z0_1_18_rllllllrlrb z0_1_18_rllllllrlrc = true := by decide +kernel
def z0_1_18_rlllllrlrc : List Claim := [⟨18,⟨1316712000,1334038400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlllllrlrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.right) z0_1_18_rlllllrlrb z0_1_18_rlllllrlrc = true := by decide +kernel
def z0_1_18_rlllllrrllc : List Claim := [⟨18,⟨2633424000,2650750400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlllllrrllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) z0_1_18_rlllllrrllb z0_1_18_rlllllrrllc = true := by decide +kernel
def z0_1_18_rlllllrrrlc : List Claim := [⟨18,⟨2633424000,2650750400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlllllrrrlh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) z0_1_18_rlllllrrrlb z0_1_18_rlllllrrrlc = true := by decide +kernel
def z0_1_18_rlllllrrrrc : List Claim := [⟨18,⟨2650750400,2668076800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlllllrrrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) z0_1_18_rlllllrrrrb z0_1_18_rlllllrrrrc = true := by decide +kernel
def z0_1_18_rllllrrlllc : List Claim := [⟨18,⟨2633424000,2650750400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllllrrlllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) z0_1_18_rllllrrlllb z0_1_18_rllllrrlllc = true := by decide +kernel
def z0_1_18_rllllrrllrc : List Claim := [⟨18,⟨2650750400,2668076800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllllrrllrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) z0_1_18_rllllrrllrb z0_1_18_rllllrrllrc = true := by decide +kernel
def z0_1_18_rllllrrlrc : List Claim := [⟨18,⟨1316712000,1334038400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllllrrlrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) z0_1_18_rllllrrlrb z0_1_18_rllllrrlrc = true := by decide +kernel
def z0_1_18_rllllrrrc : List Claim := [⟨18,⟨658356000,667019200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllllrrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.right) z0_1_18_rllllrrrb z0_1_18_rllllrrrc = true := by decide +kernel
def z0_1_18_rlllrlrlllc : List Claim := [⟨18,⟨2633424000,2650750400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlllrlrlllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) z0_1_18_rlllrlrlllb z0_1_18_rlllrlrlllc = true := by decide +kernel
def z0_1_18_rlllrlrllrc : List Claim := [⟨18,⟨2650750400,2668076800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlllrlrllrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) z0_1_18_rlllrlrllrb z0_1_18_rlllrlrllrc = true := by decide +kernel
def z0_1_18_rllrllc : List Claim := [⟨18,⟨166754800,171086400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) z0_1_18_rllrllb z0_1_18_rllrllc = true := by decide +kernel
def z0_1_18_rllrlrllc : List Claim := [⟨18,⟨667019200,675682400,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrlrllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.left) z0_1_18_rllrlrllb z0_1_18_rllrlrllc = true := by decide +kernel
def z0_1_18_rllrlrlrlc : List Claim := [⟨18,⟨1334038400,1351364800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrlrlrlh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) z0_1_18_rllrlrlrlb z0_1_18_rllrlrlrlc = true := by decide +kernel
def z0_1_18_rllrlrlrrc : List Claim := [⟨18,⟨1334038400,1351364800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrlrlrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) z0_1_18_rllrlrlrrb z0_1_18_rllrlrlrrc = true := by decide +kernel
def z0_1_18_rllrlrrc : List Claim := [⟨18,⟨337841200,342172800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrlrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) z0_1_18_rllrlrrb z0_1_18_rllrlrrc = true := by decide +kernel
def z0_1_18_rllrrllllc : List Claim := [⟨18,⟨1334038400,1351364800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrllllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) z0_1_18_rllrrllllb z0_1_18_rllrrllllc = true := by decide +kernel
def z0_1_18_rllrrlllrc : List Claim := [⟨18,⟨1334038400,1351364800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrlllrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) z0_1_18_rllrrlllrb z0_1_18_rllrrlllrc = true := by decide +kernel
def z0_1_18_rllrrllrllc : List Claim := [⟨18,⟨2668076800,2685403200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrllrllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) z0_1_18_rllrrllrllb z0_1_18_rllrrllrllc = true := by decide +kernel
def z0_1_18_rllrrllrlrc : List Claim := [⟨18,⟨2685403200,2702729600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrllrlrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) z0_1_18_rllrrllrlrb z0_1_18_rllrrllrlrc = true := by decide +kernel
def z0_1_18_rllrrllrrc : List Claim := [⟨18,⟨1334038400,1351364800,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrllrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) z0_1_18_rllrrllrrb z0_1_18_rllrrllrrc = true := by decide +kernel
def z0_1_18_rllrrlrrlc : List Claim := [⟨18,⟨1351364800,1368691200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrlrrlh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) z0_1_18_rllrrlrrlb z0_1_18_rllrrlrrlc = true := by decide +kernel
def z0_1_18_rllrrlrrrc : List Claim := [⟨18,⟨1351364800,1368691200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrlrrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) z0_1_18_rllrrlrrrb z0_1_18_rllrrlrrrc = true := by decide +kernel
def z0_1_18_rllrrrlc : List Claim := [⟨18,⟨333509600,337841200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrrlh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) z0_1_18_rllrrrlb z0_1_18_rllrrrlc = true := by decide +kernel
def z0_1_18_rllrrrrlc : List Claim := [⟨18,⟨675682400,684345600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrrrlh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.left) z0_1_18_rllrrrrlb z0_1_18_rllrrrrlc = true := by decide +kernel
def z0_1_18_rllrrrrrc : List Claim := [⟨18,⟨675682400,684345600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rllrrrrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 Cell.right) z0_1_18_rllrrrrrb z0_1_18_rllrrrrrc = true := by decide +kernel
def z0_1_18_rlrrlllc : List Claim := [⟨18,⟨333509600,337841200,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlrrlllh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) z0_1_18_rlrrlllb z0_1_18_rlrrlllc = true := by decide +kernel
def z0_1_18_rlrrllrlc : List Claim := [⟨18,⟨675682400,684345600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlrrllrlh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) z0_1_18_rlrrllrlb z0_1_18_rlrrllrlc = true := by decide +kernel
def z0_1_18_rlrrllrrc : List Claim := [⟨18,⟨675682400,684345600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rlrrllrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) z0_1_18_rlrrllrrb z0_1_18_rlrrllrrc = true := by decide +kernel
def z0_1_18_rrlrllrlc : List Claim := [⟨18,⟨675682400,684345600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rrlrllrlh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) z0_1_18_rrlrllrlb z0_1_18_rrlrllrlc = true := by decide +kernel
def z0_1_18_rrlrllrrc : List Claim := [⟨18,⟨675682400,684345600,2139122076126217810857,-800202779835673320000,54867500000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_1_18_rrlrllrrh : LJ.Edge.check grid offers (0,1,18) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) z0_1_18_rrlrllrrb z0_1_18_rrlrllrrc = true := by decide +kernel
theorem z0_1_18_ok : Q.Covered grid (book g offers) (0,1,18) cube :=
  (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_1_18_llll) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_1_18_lllrlll) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.charge z0_1_18_lllrllrll (funded g offers_ready z0_1_18_lllrllrllc z0_1_18_lllrllrllh)) (Q.Covered.free z0_1_18_lllrllrlr)) (Q.Covered.free z0_1_18_lllrllrr))) (Q.Covered.free z0_1_18_lllrlr)) (Q.Covered.free z0_1_18_lllrr))) (Q.Covered.free z0_1_18_llr)) (Q.Covered.free z0_1_18_lr)) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.charge z0_1_18_rllllllllll (funded g offers_ready z0_1_18_rllllllllllc z0_1_18_rllllllllllh)) (Q.Covered.charge z0_1_18_rlllllllllr (funded g offers_ready z0_1_18_rlllllllllrc z0_1_18_rlllllllllrh))) (Q.Covered.charge z0_1_18_rllllllllr (funded g offers_ready z0_1_18_rllllllllrc z0_1_18_rllllllllrh))) (Q.Covered.split 2 (Q.Covered.charge z0_1_18_rlllllllrl (funded g offers_ready z0_1_18_rlllllllrlc z0_1_18_rlllllllrlh)) (Q.Covered.charge z0_1_18_rlllllllrr (funded g offers_ready z0_1_18_rlllllllrrc z0_1_18_rlllllllrrh)))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_1_18_rllllllrll) (Q.Covered.charge z0_1_18_rllllllrlr (funded g offers_ready z0_1_18_rllllllrlrc z0_1_18_rllllllrlrh))) (Q.Covered.free z0_1_18_rllllllrr))) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_1_18_rlllllrll) (Q.Covered.charge z0_1_18_rlllllrlr (funded g offers_ready z0_1_18_rlllllrlrc z0_1_18_rlllllrlrh))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z0_1_18_rlllllrrll (funded g offers_ready z0_1_18_rlllllrrllc z0_1_18_rlllllrrllh)) (Q.Covered.free z0_1_18_rlllllrrlr)) (Q.Covered.split 2 (Q.Covered.charge z0_1_18_rlllllrrrl (funded g offers_ready z0_1_18_rlllllrrrlc z0_1_18_rlllllrrrlh)) (Q.Covered.charge z0_1_18_rlllllrrrr (funded g offers_ready z0_1_18_rlllllrrrrc z0_1_18_rlllllrrrrh)))))) (Q.Covered.split 2 (Q.Covered.free z0_1_18_rllllrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z0_1_18_rllllrrlll (funded g offers_ready z0_1_18_rllllrrlllc z0_1_18_rllllrrlllh)) (Q.Covered.charge z0_1_18_rllllrrllr (funded g offers_ready z0_1_18_rllllrrllrc z0_1_18_rllllrrllrh))) (Q.Covered.charge z0_1_18_rllllrrlr (funded g offers_ready z0_1_18_rllllrrlrc z0_1_18_rllllrrlrh))) (Q.Covered.charge z0_1_18_rllllrrr (funded g offers_ready z0_1_18_rllllrrrc z0_1_18_rllllrrrh))))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_1_18_rlllrll) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z0_1_18_rlllrlrlll (funded g offers_ready z0_1_18_rlllrlrlllc z0_1_18_rlllrlrlllh)) (Q.Covered.charge z0_1_18_rlllrlrllr (funded g offers_ready z0_1_18_rlllrlrllrc z0_1_18_rlllrlrllrh))) (Q.Covered.free z0_1_18_rlllrlrlr)) (Q.Covered.free z0_1_18_rlllrlrr))) (Q.Covered.free z0_1_18_rlllrr))) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.charge z0_1_18_rllrll (funded g offers_ready z0_1_18_rllrllc z0_1_18_rllrllh)) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.charge z0_1_18_rllrlrll (funded g offers_ready z0_1_18_rllrlrllc z0_1_18_rllrlrllh)) (Q.Covered.split 1 (Q.Covered.charge z0_1_18_rllrlrlrl (funded g offers_ready z0_1_18_rllrlrlrlc z0_1_18_rllrlrlrlh)) (Q.Covered.charge z0_1_18_rllrlrlrr (funded g offers_ready z0_1_18_rllrlrlrrc z0_1_18_rllrlrlrrh)))) (Q.Covered.charge z0_1_18_rllrlrr (funded g offers_ready z0_1_18_rllrlrrc z0_1_18_rllrlrrh)))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.charge z0_1_18_rllrrllll (funded g offers_ready z0_1_18_rllrrllllc z0_1_18_rllrrllllh)) (Q.Covered.charge z0_1_18_rllrrlllr (funded g offers_ready z0_1_18_rllrrlllrc z0_1_18_rllrrlllrh))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z0_1_18_rllrrllrll (funded g offers_ready z0_1_18_rllrrllrllc z0_1_18_rllrrllrllh)) (Q.Covered.charge z0_1_18_rllrrllrlr (funded g offers_ready z0_1_18_rllrrllrlrc z0_1_18_rllrrllrlrh))) (Q.Covered.charge z0_1_18_rllrrllrr (funded g offers_ready z0_1_18_rllrrllrrc z0_1_18_rllrrllrrh)))) (Q.Covered.split 0 (Q.Covered.free z0_1_18_rllrrlrl) (Q.Covered.split 1 (Q.Covered.charge z0_1_18_rllrrlrrl (funded g offers_ready z0_1_18_rllrrlrrlc z0_1_18_rllrrlrrlh)) (Q.Covered.charge z0_1_18_rllrrlrrr (funded g offers_ready z0_1_18_rllrrlrrrc z0_1_18_rllrrlrrrh))))) (Q.Covered.split 2 (Q.Covered.charge z0_1_18_rllrrrl (funded g offers_ready z0_1_18_rllrrrlc z0_1_18_rllrrrlh)) (Q.Covered.split 0 (Q.Covered.charge z0_1_18_rllrrrrl (funded g offers_ready z0_1_18_rllrrrrlc z0_1_18_rllrrrrlh)) (Q.Covered.charge z0_1_18_rllrrrrr (funded g offers_ready z0_1_18_rllrrrrrc z0_1_18_rllrrrrrh))))))) (Q.Covered.split 2 (Q.Covered.free z0_1_18_rlrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z0_1_18_rlrrlll (funded g offers_ready z0_1_18_rlrrlllc z0_1_18_rlrrlllh)) (Q.Covered.split 0 (Q.Covered.charge z0_1_18_rlrrllrl (funded g offers_ready z0_1_18_rlrrllrlc z0_1_18_rlrrllrlh)) (Q.Covered.charge z0_1_18_rlrrllrr (funded g offers_ready z0_1_18_rlrrllrrc z0_1_18_rlrrllrrh)))) (Q.Covered.free z0_1_18_rlrrlr)) (Q.Covered.free z0_1_18_rlrrr)))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_1_18_rrll) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_1_18_rrlrlll) (Q.Covered.split 0 (Q.Covered.charge z0_1_18_rrlrllrl (funded g offers_ready z0_1_18_rrlrllrlc z0_1_18_rrlrllrlh)) (Q.Covered.charge z0_1_18_rrlrllrr (funded g offers_ready z0_1_18_rrlrllrrc z0_1_18_rrlrllrrh)))) (Q.Covered.free z0_1_18_rrlrlr)) (Q.Covered.free z0_1_18_rrlrr))) (Q.Covered.free z0_1_18_rrr))))
theorem z0_1_19_ok : Q.Covered grid (book g offers) (0,1,19) cube :=
  (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_1_19_lllll) (Q.Covered.split 1 (Q.Covered.free z0_1_19_llllrl) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_1_19_llllrrll) (Q.Covered.free z0_1_19_llllrrlr)) (Q.Covered.free z0_1_19_llllrrr)))) (Q.Covered.free z0_1_19_lllr)) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z0_1_19_llrlll) (Q.Covered.free z0_1_19_llrllr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z0_1_19_llrlrll) (Q.Covered.free z0_1_19_llrlrlr)) (Q.Covered.free z0_1_19_llrlrr))) (Q.Covered.split 0 (Q.Covered.free z0_1_19_llrrl) (Q.Covered.split 1 (Q.Covered.free z0_1_19_llrrrl) (Q.Covered.free z0_1_19_llrrrr))))) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_1_19_lrllllll) (Q.Covered.free z0_1_19_lrlllllr)) (Q.Covered.free z0_1_19_lrllllr)) (Q.Covered.split 2 (Q.Covered.free z0_1_19_lrlllrl) (Q.Covered.free z0_1_19_lrlllrr))) (Q.Covered.free z0_1_19_lrllr)) (Q.Covered.free z0_1_19_lrlr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_1_19_lrrllll) (Q.Covered.free z0_1_19_lrrlllr)) (Q.Covered.split 0 (Q.Covered.free z0_1_19_lrrllrl) (Q.Covered.free z0_1_19_lrrllrr))) (Q.Covered.split 1 (Q.Covered.free z0_1_19_lrrlrl) (Q.Covered.free z0_1_19_lrrlrr))) (Q.Covered.split 0 (Q.Covered.free z0_1_19_lrrrl) (Q.Covered.free z0_1_19_lrrrr))))) (Q.Covered.split 0 (Q.Covered.free z0_1_19_rl) (Q.Covered.split 1 (Q.Covered.free z0_1_19_rrl) (Q.Covered.free z0_1_19_rrr))))
theorem z0_1_20_ok : Q.Covered grid (book g offers) (0,1,20) cube :=
  (Q.Covered.free z0_1_20_)
theorem z0_1_21_ok : Q.Covered grid (book g offers) (0,1,21) cube :=
  (Q.Covered.free z0_1_21_)
theorem z0_1_22_ok : Q.Covered grid (book g offers) (0,1,22) cube :=
  (Q.Covered.free z0_1_22_)
theorem z0_1_23_ok : Q.Covered grid (book g offers) (0,1,23) cube :=
  (Q.Covered.free z0_1_23_)
theorem z0_1_24_ok : Q.Covered grid (book g offers) (0,1,24) cube :=
  (Q.Covered.free z0_1_24_)
theorem z0_2_2_ok : Q.Covered grid (book g offers) (0,2,2) cube :=
  (Q.Covered.free z0_2_2_)
theorem z0_2_3_ok : Q.Covered grid (book g offers) (0,2,3) cube :=
  (Q.Covered.free z0_2_3_)
theorem z0_2_4_ok : Q.Covered grid (book g offers) (0,2,4) cube :=
  (Q.Covered.free z0_2_4_)
theorem z0_2_5_ok : Q.Covered grid (book g offers) (0,2,5) cube :=
  (Q.Covered.free z0_2_5_)
theorem z0_2_6_ok : Q.Covered grid (book g offers) (0,2,6) cube :=
  (Q.Covered.free z0_2_6_)
theorem z0_2_7_ok : Q.Covered grid (book g offers) (0,2,7) cube :=
  (Q.Covered.free z0_2_7_)
theorem z0_2_8_ok : Q.Covered grid (book g offers) (0,2,8) cube :=
  (Q.Covered.free z0_2_8_)
theorem z0_2_9_ok : Q.Covered grid (book g offers) (0,2,9) cube :=
  (Q.Covered.free z0_2_9_)
theorem z0_2_10_ok : Q.Covered grid (book g offers) (0,2,10) cube :=
  (Q.Covered.free z0_2_10_)
theorem z0_2_11_ok : Q.Covered grid (book g offers) (0,2,11) cube :=
  (Q.Covered.free z0_2_11_)
theorem z0_2_12_ok : Q.Covered grid (book g offers) (0,2,12) cube :=
  (Q.Covered.free z0_2_12_)
theorem z0_2_13_ok : Q.Covered grid (book g offers) (0,2,13) cube :=
  (Q.Covered.free z0_2_13_)
theorem z0_2_14_ok : Q.Covered grid (book g offers) (0,2,14) cube :=
  (Q.Covered.free z0_2_14_)
theorem z0_2_15_ok : Q.Covered grid (book g offers) (0,2,15) cube :=
  (Q.Covered.free z0_2_15_)
theorem z0_2_16_ok : Q.Covered grid (book g offers) (0,2,16) cube :=
  (Q.Covered.free z0_2_16_)
theorem z0_2_17_ok : Q.Covered grid (book g offers) (0,2,17) cube :=
  (Q.Covered.free z0_2_17_)
theorem z0_2_18_ok : Q.Covered grid (book g offers) (0,2,18) cube :=
  (Q.Covered.free z0_2_18_)
theorem z0_2_19_ok : Q.Covered grid (book g offers) (0,2,19) cube :=
  (Q.Covered.split 0 (Q.Covered.free z0_2_19_l) (Q.Covered.free z0_2_19_r))
theorem z0_2_20_ok : Q.Covered grid (book g offers) (0,2,20) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_2_20_lll) (Q.Covered.split 1 (Q.Covered.free z0_2_20_llrl) (Q.Covered.free z0_2_20_llrr))) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_2_20_lrll) (Q.Covered.split 0 (Q.Covered.free z0_2_20_lrlrl) (Q.Covered.split 1 (Q.Covered.free z0_2_20_lrlrrl) (Q.Covered.free z0_2_20_lrlrrr)))) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_2_20_lrrll) (Q.Covered.split 0 (Q.Covered.free z0_2_20_lrrlrl) (Q.Covered.split 1 (Q.Covered.free z0_2_20_lrrlrrl) (Q.Covered.free z0_2_20_lrrlrrr)))) (Q.Covered.free z0_2_20_lrrr)))) (Q.Covered.free z0_2_20_r))
theorem z0_2_21_ok : Q.Covered grid (book g offers) (0,2,21) cube :=
  (Q.Covered.free z0_2_21_)
theorem z0_2_22_ok : Q.Covered grid (book g offers) (0,2,22) cube :=
  (Q.Covered.free z0_2_22_)
theorem z0_2_23_ok : Q.Covered grid (book g offers) (0,2,23) cube :=
  (Q.Covered.free z0_2_23_)
theorem z0_2_24_ok : Q.Covered grid (book g offers) (0,2,24) cube :=
  (Q.Covered.free z0_2_24_)
theorem z0_3_3_ok : Q.Covered grid (book g offers) (0,3,3) cube :=
  (Q.Covered.free z0_3_3_)
theorem z0_3_4_ok : Q.Covered grid (book g offers) (0,3,4) cube :=
  (Q.Covered.free z0_3_4_)
theorem z0_3_5_ok : Q.Covered grid (book g offers) (0,3,5) cube :=
  (Q.Covered.free z0_3_5_)
theorem z0_3_6_ok : Q.Covered grid (book g offers) (0,3,6) cube :=
  (Q.Covered.free z0_3_6_)
theorem z0_3_7_ok : Q.Covered grid (book g offers) (0,3,7) cube :=
  (Q.Covered.free z0_3_7_)
theorem z0_3_8_ok : Q.Covered grid (book g offers) (0,3,8) cube :=
  (Q.Covered.free z0_3_8_)
theorem z0_3_9_ok : Q.Covered grid (book g offers) (0,3,9) cube :=
  (Q.Covered.free z0_3_9_)
theorem z0_3_10_ok : Q.Covered grid (book g offers) (0,3,10) cube :=
  (Q.Covered.free z0_3_10_)
theorem z0_3_11_ok : Q.Covered grid (book g offers) (0,3,11) cube :=
  (Q.Covered.free z0_3_11_)
theorem z0_3_12_ok : Q.Covered grid (book g offers) (0,3,12) cube :=
  (Q.Covered.free z0_3_12_)
theorem z0_3_13_ok : Q.Covered grid (book g offers) (0,3,13) cube :=
  (Q.Covered.free z0_3_13_)
theorem z0_3_14_ok : Q.Covered grid (book g offers) (0,3,14) cube :=
  (Q.Covered.free z0_3_14_)
theorem z0_3_15_ok : Q.Covered grid (book g offers) (0,3,15) cube :=
  (Q.Covered.free z0_3_15_)
theorem z0_3_16_ok : Q.Covered grid (book g offers) (0,3,16) cube :=
  (Q.Covered.free z0_3_16_)
theorem z0_3_17_ok : Q.Covered grid (book g offers) (0,3,17) cube :=
  (Q.Covered.free z0_3_17_)
theorem z0_3_18_ok : Q.Covered grid (book g offers) (0,3,18) cube :=
  (Q.Covered.free z0_3_18_)
theorem z0_3_19_ok : Q.Covered grid (book g offers) (0,3,19) cube :=
  (Q.Covered.free z0_3_19_)
def z0_3_20_rrrlc : List Claim := [⟨16,⟨48173600,49561600,-2815011961377617137247,935150017482951320000,349500000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨48173600,49561600,-2064807168814917951937,685931174186287720000,3495000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_3_20_rrrlh : LJ.Edge.check grid offers (0,3,20) (chop (chop (chop (chop cube 2 Cell.right) 1 Cell.right) 1 Cell.right) 0 Cell.left) z0_3_20_rrrlb z0_3_20_rrrlc = true := by decide +kernel
theorem z0_3_20_ok : Q.Covered grid (book g offers) (0,3,20) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z0_3_20_ll) (Q.Covered.free z0_3_20_lr)) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z0_3_20_rll) (Q.Covered.free z0_3_20_rlr)) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z0_3_20_rrll) (Q.Covered.free z0_3_20_rrlr)) (Q.Covered.split 0 (Q.Covered.charge z0_3_20_rrrl (funded g offers_ready z0_3_20_rrrlc z0_3_20_rrrlh)) (Q.Covered.free z0_3_20_rrrr)))))
def z0_3_21_lrrlc : List Claim := [⟨16,⟨49561600,50566800,38140211836462104137,-11837341993455080000,6300000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨49561600,50566800,2210087391507573691033,-685931174186287720000,4977000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_3_21_lrrlh : LJ.Edge.check grid offers (0,3,21) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) z0_3_21_lrrlb z0_3_21_lrrlc = true := by decide +kernel
theorem z0_3_21_ok : Q.Covered grid (book g offers) (0,3,21) cube :=
  (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_3_21_ll) (Q.Covered.split 1 (Q.Covered.free z0_3_21_lrl) (Q.Covered.split 2 (Q.Covered.charge z0_3_21_lrrl (funded g offers_ready z0_3_21_lrrlc z0_3_21_lrrlh)) (Q.Covered.free z0_3_21_lrrr)))) (Q.Covered.free z0_3_21_r))
theorem z0_3_22_ok : Q.Covered grid (book g offers) (0,3,22) cube :=
  (Q.Covered.free z0_3_22_)
theorem z0_3_23_ok : Q.Covered grid (book g offers) (0,3,23) cube :=
  (Q.Covered.free z0_3_23_)
theorem z0_3_24_ok : Q.Covered grid (book g offers) (0,3,24) cube :=
  (Q.Covered.free z0_3_24_)
theorem z0_4_4_ok : Q.Covered grid (book g offers) (0,4,4) cube :=
  (Q.Covered.free z0_4_4_)
theorem z0_4_5_ok : Q.Covered grid (book g offers) (0,4,5) cube :=
  (Q.Covered.free z0_4_5_)
theorem z0_4_6_ok : Q.Covered grid (book g offers) (0,4,6) cube :=
  (Q.Covered.free z0_4_6_)
theorem z0_4_7_ok : Q.Covered grid (book g offers) (0,4,7) cube :=
  (Q.Covered.free z0_4_7_)
theorem z0_4_8_ok : Q.Covered grid (book g offers) (0,4,8) cube :=
  (Q.Covered.free z0_4_8_)
theorem z0_4_9_ok : Q.Covered grid (book g offers) (0,4,9) cube :=
  (Q.Covered.free z0_4_9_)
theorem z0_4_10_ok : Q.Covered grid (book g offers) (0,4,10) cube :=
  (Q.Covered.free z0_4_10_)
theorem z0_4_11_ok : Q.Covered grid (book g offers) (0,4,11) cube :=
  (Q.Covered.free z0_4_11_)
theorem z0_4_12_ok : Q.Covered grid (book g offers) (0,4,12) cube :=
  (Q.Covered.free z0_4_12_)
theorem z0_4_13_ok : Q.Covered grid (book g offers) (0,4,13) cube :=
  (Q.Covered.free z0_4_13_)
theorem z0_4_14_ok : Q.Covered grid (book g offers) (0,4,14) cube :=
  (Q.Covered.free z0_4_14_)
theorem z0_4_15_ok : Q.Covered grid (book g offers) (0,4,15) cube :=
  (Q.Covered.free z0_4_15_)
theorem z0_4_16_ok : Q.Covered grid (book g offers) (0,4,16) cube :=
  (Q.Covered.free z0_4_16_)
theorem z0_4_17_ok : Q.Covered grid (book g offers) (0,4,17) cube :=
  (Q.Covered.free z0_4_17_)
theorem z0_4_18_ok : Q.Covered grid (book g offers) (0,4,18) cube :=
  (Q.Covered.free z0_4_18_)
theorem z0_4_19_ok : Q.Covered grid (book g offers) (0,4,19) cube :=
  (Q.Covered.free z0_4_19_)
def z0_4_20_rlllc : List Claim := [⟨16,⟨48173600,49561600,-2815011961377617137247,935150017482951320000,349500000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨48173600,49561600,-2064807168814917951937,685931174186287720000,3495000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_4_20_rlllh : LJ.Edge.check grid offers (0,4,20) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 1 Cell.left) z0_4_20_rlllb z0_4_20_rlllc = true := by decide +kernel
def z0_4_20_rllrc : List Claim := [⟨16,⟨48173600,49561600,-2815011961377617137247,935150017482951320000,349500000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨48173600,49561600,-2064807168814917951937,685931174186287720000,3495000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_4_20_rllrh : LJ.Edge.check grid offers (0,4,20) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 1 Cell.right) z0_4_20_rllrb z0_4_20_rllrc = true := by decide +kernel
def z0_4_20_rlrlc : List Claim := [⟨16,⟨48173600,49561600,-2815011961377617137247,935150017482951320000,349500000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨48173600,49561600,-2064807168814917951937,685931174186287720000,3495000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_4_20_rlrlh : LJ.Edge.check grid offers (0,4,20) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.right) 1 Cell.left) z0_4_20_rlrlb z0_4_20_rlrlc = true := by decide +kernel
theorem z0_4_20_ok : Q.Covered grid (book g offers) (0,4,20) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z0_4_20_ll) (Q.Covered.free z0_4_20_lr)) (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.charge z0_4_20_rlll (funded g offers_ready z0_4_20_rlllc z0_4_20_rlllh)) (Q.Covered.charge z0_4_20_rllr (funded g offers_ready z0_4_20_rllrc z0_4_20_rllrh))) (Q.Covered.split 1 (Q.Covered.charge z0_4_20_rlrl (funded g offers_ready z0_4_20_rlrlc z0_4_20_rlrlh)) (Q.Covered.free z0_4_20_rlrr))) (Q.Covered.free z0_4_20_rr)))
def z0_4_21_lllrc : List Claim := [⟨16,⟨49561600,50566800,38140211836462104137,-11837341993455080000,6300000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨49561600,50566800,2210087391507573691033,-685931174186287720000,4977000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_4_21_lllrh : LJ.Edge.check grid offers (0,4,21) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 2 Cell.left) 0 Cell.right) z0_4_21_lllrb z0_4_21_lllrc = true := by decide +kernel
def z0_4_21_lrllc : List Claim := [⟨16,⟨49561600,50566800,38140211836462104137,-11837341993455080000,6300000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩,⟨1,⟨49561600,50566800,2210087391507573691033,-685931174186287720000,4977000000000000000000000,1048576,0,1048576,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z0_4_21_lrllh : LJ.Edge.check grid offers (0,4,21) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 Cell.left) z0_4_21_lrllb z0_4_21_lrllc = true := by decide +kernel
theorem z0_4_21_ok : Q.Covered grid (book g offers) (0,4,21) cube :=
  (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z0_4_21_llll) (Q.Covered.charge z0_4_21_lllr (funded g offers_ready z0_4_21_lllrc z0_4_21_lllrh))) (Q.Covered.free z0_4_21_llr)) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.charge z0_4_21_lrll (funded g offers_ready z0_4_21_lrllc z0_4_21_lrllh)) (Q.Covered.free z0_4_21_lrlr)) (Q.Covered.split 0 (Q.Covered.free z0_4_21_lrrl) (Q.Covered.free z0_4_21_lrrr)))) (Q.Covered.split 0 (Q.Covered.free z0_4_21_rl) (Q.Covered.split 2 (Q.Covered.free z0_4_21_rrl) (Q.Covered.free z0_4_21_rrr))))
theorem z0_4_22_ok : Q.Covered grid (book g offers) (0,4,22) cube :=
  (Q.Covered.free z0_4_22_)
theorem z0_4_23_ok : Q.Covered grid (book g offers) (0,4,23) cube :=
  (Q.Covered.free z0_4_23_)
theorem z0_4_24_ok : Q.Covered grid (book g offers) (0,4,24) cube :=
  (Q.Covered.free z0_4_24_)
theorem z0_5_5_ok : Q.Covered grid (book g offers) (0,5,5) cube :=
  (Q.Covered.free z0_5_5_)
theorem z0_5_6_ok : Q.Covered grid (book g offers) (0,5,6) cube :=
  (Q.Covered.free z0_5_6_)
theorem z0_5_7_ok : Q.Covered grid (book g offers) (0,5,7) cube :=
  (Q.Covered.free z0_5_7_)
theorem z0_5_8_ok : Q.Covered grid (book g offers) (0,5,8) cube :=
  (Q.Covered.free z0_5_8_)
theorem z0_5_9_ok : Q.Covered grid (book g offers) (0,5,9) cube :=
  (Q.Covered.free z0_5_9_)
theorem z0_5_10_ok : Q.Covered grid (book g offers) (0,5,10) cube :=
  (Q.Covered.free z0_5_10_)
theorem z0_5_11_ok : Q.Covered grid (book g offers) (0,5,11) cube :=
  (Q.Covered.free z0_5_11_)
theorem z0_5_12_ok : Q.Covered grid (book g offers) (0,5,12) cube :=
  (Q.Covered.free z0_5_12_)
theorem z0_5_13_ok : Q.Covered grid (book g offers) (0,5,13) cube :=
  (Q.Covered.free z0_5_13_)
theorem z0_5_14_ok : Q.Covered grid (book g offers) (0,5,14) cube :=
  (Q.Covered.free z0_5_14_)
theorem z0_5_15_ok : Q.Covered grid (book g offers) (0,5,15) cube :=
  (Q.Covered.free z0_5_15_)
def keys000 : List Index := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,0,5),(0,0,6),(0,0,7),(0,0,8),(0,0,9),(0,0,10),(0,0,11),(0,0,12),(0,0,13),(0,0,14),(0,0,15),(0,0,16),(0,0,17),(0,0,18),(0,0,19),(0,0,20),(0,0,21),(0,0,22),(0,0,23),(0,0,24),(0,1,1),(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,1,7),(0,1,8),(0,1,9),(0,1,10),(0,1,11),(0,1,12),(0,1,13),(0,1,14),(0,1,15),(0,1,16),(0,1,17),(0,1,18),(0,1,19),(0,1,20),(0,1,21),(0,1,22),(0,1,23),(0,1,24),(0,2,2),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,2,7),(0,2,8),(0,2,9),(0,2,10),(0,2,11),(0,2,12),(0,2,13),(0,2,14),(0,2,15),(0,2,16),(0,2,17),(0,2,18),(0,2,19),(0,2,20),(0,2,21),(0,2,22),(0,2,23),(0,2,24),(0,3,3),(0,3,4),(0,3,5),(0,3,6),(0,3,7),(0,3,8),(0,3,9),(0,3,10),(0,3,11),(0,3,12),(0,3,13),(0,3,14),(0,3,15),(0,3,16),(0,3,17),(0,3,18),(0,3,19),(0,3,20),(0,3,21),(0,3,22),(0,3,23),(0,3,24),(0,4,4),(0,4,5),(0,4,6),(0,4,7),(0,4,8),(0,4,9),(0,4,10),(0,4,11),(0,4,12),(0,4,13),(0,4,14),(0,4,15),(0,4,16),(0,4,17),(0,4,18),(0,4,19),(0,4,20),(0,4,21),(0,4,22),(0,4,23),(0,4,24),(0,5,5),(0,5,6),(0,5,7),(0,5,8),(0,5,9),(0,5,10),(0,5,11),(0,5,12),(0,5,13),(0,5,14),(0,5,15)]
theorem ok000 : ∀ r ∈ keys000, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z0_0_0_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_1_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_2_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_3_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_4_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_5_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_6_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_7_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_8_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_0_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_1_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_2_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_3_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_4_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_5_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_6_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_7_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_8_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_1_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_2_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_3_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_4_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_5_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_6_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_7_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_8_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_2_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_3_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_4_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_5_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_6_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_7_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_8_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_3_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_4_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_5_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_6_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_7_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_8_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_15_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_16_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_17_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_18_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_19_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_20_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_21_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_22_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_23_ok g,
  List.forall_mem_cons.mpr ⟨z0_4_24_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_5_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_6_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_7_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_8_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_9_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_10_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_11_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_12_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_13_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_14_ok g,
  List.forall_mem_cons.mpr ⟨z0_5_15_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
