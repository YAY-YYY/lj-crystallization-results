import LJ.C7.Offers
import LJ.C7.F132
import LJ.C7.F133
import LJ.C7.F134
import LJ.C7.F135
import LJ.C7.F136
import LJ.C7.F137

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
theorem z16_21_24_ok : Q.Covered grid (book g offers) (16,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_21_24_lll) (Q.Covered.free z16_21_24_llr)) (Q.Covered.free z16_21_24_lr)) (Q.Covered.split 2 (Q.Covered.free z16_21_24_rl) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_21_24_rrll) (Q.Covered.split 2 (Q.Covered.free z16_21_24_rrlrl) (Q.Covered.free z16_21_24_rrlrr))) (Q.Covered.split 2 (Q.Covered.free z16_21_24_rrrl) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z16_21_24_rrrrlll) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z16_21_24_rrrrllrll) (Q.Covered.free z16_21_24_rrrrllrlr)) (Q.Covered.free z16_21_24_rrrrllrr))) (Q.Covered.free z16_21_24_rrrrlr)) (Q.Covered.free z16_21_24_rrrrr))))))
theorem z16_22_22_ok : Q.Covered grid (book g offers) (16,22,22) cube :=
  (Q.Covered.free z16_22_22_)
theorem z16_22_23_ok : Q.Covered grid (book g offers) (16,22,23) cube :=
  (Q.Covered.free z16_22_23_)
theorem z16_22_24_ok : Q.Covered grid (book g offers) (16,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_22_24_lll) (Q.Covered.free z16_22_24_llr)) (Q.Covered.free z16_22_24_lr)) (Q.Covered.split 2 (Q.Covered.free z16_22_24_rl) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_22_24_rrll) (Q.Covered.split 1 (Q.Covered.free z16_22_24_rrlrl) (Q.Covered.split 2 (Q.Covered.free z16_22_24_rrlrrl) (Q.Covered.free z16_22_24_rrlrrr)))) (Q.Covered.split 2 (Q.Covered.free z16_22_24_rrrl) (Q.Covered.free z16_22_24_rrrr)))))
theorem z16_23_23_ok : Q.Covered grid (book g offers) (16,23,23) cube :=
  (Q.Covered.free z16_23_23_)
theorem z16_23_24_ok : Q.Covered grid (book g offers) (16,23,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_23_24_lll) (Q.Covered.free z16_23_24_llr)) (Q.Covered.split 2 (Q.Covered.free z16_23_24_lrl) (Q.Covered.free z16_23_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z16_23_24_rll) (Q.Covered.free z16_23_24_rlr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z16_23_24_rrll) (Q.Covered.free z16_23_24_rrlr)) (Q.Covered.split 2 (Q.Covered.free z16_23_24_rrrl) (Q.Covered.free z16_23_24_rrrr)))))
theorem z17_17_17_ok : Q.Covered grid (book g offers) (17,17,17) cube :=
  (Q.Covered.free z17_17_17_)
theorem z17_17_18_ok : Q.Covered grid (book g offers) (17,17,18) cube :=
  (Q.Covered.free z17_17_18_)
theorem z17_17_19_ok : Q.Covered grid (book g offers) (17,17,19) cube :=
  (Q.Covered.free z17_17_19_)
theorem z17_17_20_ok : Q.Covered grid (book g offers) (17,17,20) cube :=
  (Q.Covered.free z17_17_20_)
theorem z17_17_21_ok : Q.Covered grid (book g offers) (17,17,21) cube :=
  (Q.Covered.free z17_17_21_)
theorem z17_17_22_ok : Q.Covered grid (book g offers) (17,17,22) cube :=
  (Q.Covered.free z17_17_22_)
theorem z17_17_23_ok : Q.Covered grid (book g offers) (17,17,23) cube :=
  (Q.Covered.free z17_17_23_)
theorem z17_17_24_ok : Q.Covered grid (book g offers) (17,17,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_17_24_ll) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_17_24_lrll) (Q.Covered.free z17_17_24_lrlr)) (Q.Covered.split 2 (Q.Covered.free z17_17_24_lrrl) (Q.Covered.free z17_17_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_17_24_rll) (Q.Covered.split 2 (Q.Covered.free z17_17_24_rlrl) (Q.Covered.split 2 (Q.Covered.free z17_17_24_rlrrl) (Q.Covered.split 0 (Q.Covered.free z17_17_24_rlrrrl) (Q.Covered.split 1 (Q.Covered.free z17_17_24_rlrrrrl) (Q.Covered.free z17_17_24_rlrrrrr)))))) (Q.Covered.split 2 (Q.Covered.free z17_17_24_rrl) (Q.Covered.split 2 (Q.Covered.free z17_17_24_rrrl) (Q.Covered.split 0 (Q.Covered.free z17_17_24_rrrrl) (Q.Covered.split 1 (Q.Covered.free z17_17_24_rrrrrl) (Q.Covered.split 2 (Q.Covered.free z17_17_24_rrrrrrl) (Q.Covered.split 0 (Q.Covered.free z17_17_24_rrrrrrrl) (Q.Covered.split 1 (Q.Covered.free z17_17_24_rrrrrrrrl) (Q.Covered.split 2 (Q.Covered.free z17_17_24_rrrrrrrrrl) (Q.Covered.free z17_17_24_rrrrrrrrrr)))))))))))
theorem z17_18_18_ok : Q.Covered grid (book g offers) (17,18,18) cube :=
  (Q.Covered.free z17_18_18_)
theorem z17_18_19_ok : Q.Covered grid (book g offers) (17,18,19) cube :=
  (Q.Covered.free z17_18_19_)
theorem z17_18_20_ok : Q.Covered grid (book g offers) (17,18,20) cube :=
  (Q.Covered.free z17_18_20_)
theorem z17_18_21_ok : Q.Covered grid (book g offers) (17,18,21) cube :=
  (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z17_18_21_ll) (Q.Covered.free z17_18_21_lr)) (Q.Covered.free z17_18_21_r))
theorem z17_18_22_ok : Q.Covered grid (book g offers) (17,18,22) cube :=
  (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z17_18_22_ll) (Q.Covered.free z17_18_22_lr)) (Q.Covered.free z17_18_22_r))
theorem z17_18_23_ok : Q.Covered grid (book g offers) (17,18,23) cube :=
  (Q.Covered.split 1 (Q.Covered.free z17_18_23_l) (Q.Covered.split 2 (Q.Covered.free z17_18_23_rl) (Q.Covered.free z17_18_23_rr)))
theorem z17_18_24_ok : Q.Covered grid (book g offers) (17,18,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_18_24_ll) (Q.Covered.split 2 (Q.Covered.free z17_18_24_lrl) (Q.Covered.split 2 (Q.Covered.free z17_18_24_lrrl) (Q.Covered.free z17_18_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_18_24_rll) (Q.Covered.free z17_18_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z17_18_24_rrl) (Q.Covered.split 2 (Q.Covered.free z17_18_24_rrrl) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z17_18_24_rrrrll) (Q.Covered.split 2 (Q.Covered.free z17_18_24_rrrrlrl) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z17_18_24_rrrrlrrll) (Q.Covered.split 2 (Q.Covered.free z17_18_24_rrrrlrrlrl) (Q.Covered.free z17_18_24_rrrrlrrlrr))) (Q.Covered.free z17_18_24_rrrrlrrr)))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z17_18_24_rrrrrll) (Q.Covered.split 1 (Q.Covered.free z17_18_24_rrrrrlrl) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z17_18_24_rrrrrlrrll) (Q.Covered.free z17_18_24_rrrrrlrrlr)) (Q.Covered.split 2 (Q.Covered.free z17_18_24_rrrrrlrrrl) (Q.Covered.free z17_18_24_rrrrrlrrrr))))) (Q.Covered.split 2 (Q.Covered.free z17_18_24_rrrrrrl) (Q.Covered.split 1 (Q.Covered.free z17_18_24_rrrrrrrl) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z17_18_24_rrrrrrrrll) (Q.Covered.free z17_18_24_rrrrrrrrlr)) (Q.Covered.free z17_18_24_rrrrrrrrr))))))))))
theorem z17_19_19_ok : Q.Covered grid (book g offers) (17,19,19) cube :=
  (Q.Covered.free z17_19_19_)
theorem z17_19_20_ok : Q.Covered grid (book g offers) (17,19,20) cube :=
  (Q.Covered.free z17_19_20_)
theorem z17_19_21_ok : Q.Covered grid (book g offers) (17,19,21) cube :=
  (Q.Covered.free z17_19_21_)
theorem z17_19_22_ok : Q.Covered grid (book g offers) (17,19,22) cube :=
  (Q.Covered.free z17_19_22_)
def z17_19_23_rc : List Claim := [⟨19,⟨8108125,8611250,-6485547904469234223,1601308074094483200,10900000000000000000000000,100223,9415024321783,100223,9415024321783,0,⟨118487179593863,115839132828420,122903958843554,120398804565209,123281272280197,120714566338724,127789161202594,125343391993019⟩⟩⟩,⟨2,⟨8108125,8611250,-101509098922562151457,25063008105566828800,20437500000000000000000,127804,11892675701624,0,0,0,⟨118487179593863,115839132828420,122903958843554,120398804565209,123281272280197,120714566338724,127789161202594,125343391993019⟩⟩⟩]
theorem z17_19_23_rh : LJ.Edge.check grid offers (17,19,23) (chop cube 2 Cell.right) z17_19_23_rb z17_19_23_rc = true := by decide +kernel
theorem z17_19_23_ok : Q.Covered grid (book g offers) (17,19,23) cube :=
  (Q.Covered.split 2 (Q.Covered.free z17_19_23_l) (Q.Covered.charge z17_19_23_r (funded g offers_ready z17_19_23_rc z17_19_23_rh)))
theorem z17_19_24_ok : Q.Covered grid (book g offers) (17,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_19_24_lll) (Q.Covered.free z17_19_24_llr)) (Q.Covered.split 2 (Q.Covered.free z17_19_24_lrl) (Q.Covered.free z17_19_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_19_24_rlll) (Q.Covered.free z17_19_24_rllr)) (Q.Covered.free z17_19_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z17_19_24_rrl) (Q.Covered.split 2 (Q.Covered.free z17_19_24_rrrl) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z17_19_24_rrrrlll) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z17_19_24_rrrrllrlll) (Q.Covered.free z17_19_24_rrrrllrllr)) (Q.Covered.split 2 (Q.Covered.free z17_19_24_rrrrllrlrl) (Q.Covered.free z17_19_24_rrrrllrlrr))) (Q.Covered.free z17_19_24_rrrrllrr))) (Q.Covered.split 2 (Q.Covered.free z17_19_24_rrrrlrl) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z17_19_24_rrrrlrrlll) (Q.Covered.free z17_19_24_rrrrlrrllr)) (Q.Covered.free z17_19_24_rrrrlrrlr)) (Q.Covered.free z17_19_24_rrrrlrrr)))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z17_19_24_rrrrrll) (Q.Covered.free z17_19_24_rrrrrlr)) (Q.Covered.free z17_19_24_rrrrrr)))))))
theorem z17_20_20_ok : Q.Covered grid (book g offers) (17,20,20) cube :=
  (Q.Covered.free z17_20_20_)
theorem z17_20_21_ok : Q.Covered grid (book g offers) (17,20,21) cube :=
  (Q.Covered.free z17_20_21_)
theorem z17_20_22_ok : Q.Covered grid (book g offers) (17,20,22) cube :=
  (Q.Covered.free z17_20_22_)
def z17_20_23_rc : List Claim := [⟨19,⟨8108125,8611250,-6485547904469234223,1601308074094483200,10900000000000000000000000,100223,9415024321783,100223,9415024321783,0,⟨122903958843554,120398804565209,125687393319057,123280441940326,127789161202594,125343391993019,130642233719537,128280533130947⟩⟩⟩,⟨2,⟨8108125,8611250,-101509098922562151457,25063008105566828800,20437500000000000000000,127804,11892675701624,0,0,0,⟨122903958843554,120398804565209,125687393319057,123280441940326,127789161202594,125343391993019,130642233719537,128280533130947⟩⟩⟩]
theorem z17_20_23_rh : LJ.Edge.check grid offers (17,20,23) (chop cube 2 Cell.right) z17_20_23_rb z17_20_23_rc = true := by decide +kernel
theorem z17_20_23_ok : Q.Covered grid (book g offers) (17,20,23) cube :=
  (Q.Covered.split 2 (Q.Covered.free z17_20_23_l) (Q.Covered.charge z17_20_23_r (funded g offers_ready z17_20_23_rc z17_20_23_rh)))
theorem z17_20_24_ok : Q.Covered grid (book g offers) (17,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_20_24_lll) (Q.Covered.free z17_20_24_llr)) (Q.Covered.free z17_20_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_20_24_rlll) (Q.Covered.free z17_20_24_rllr)) (Q.Covered.free z17_20_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z17_20_24_rrl) (Q.Covered.split 2 (Q.Covered.free z17_20_24_rrrl) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z17_20_24_rrrrlll) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z17_20_24_rrrrllrll) (Q.Covered.free z17_20_24_rrrrllrlr)) (Q.Covered.free z17_20_24_rrrrllrr))) (Q.Covered.free z17_20_24_rrrrlr)) (Q.Covered.free z17_20_24_rrrrr))))))
theorem z17_21_21_ok : Q.Covered grid (book g offers) (17,21,21) cube :=
  (Q.Covered.free z17_21_21_)
theorem z17_21_22_ok : Q.Covered grid (book g offers) (17,21,22) cube :=
  (Q.Covered.free z17_21_22_)
theorem z17_21_23_ok : Q.Covered grid (book g offers) (17,21,23) cube :=
  (Q.Covered.free z17_21_23_)
theorem z17_21_24_ok : Q.Covered grid (book g offers) (17,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_21_24_lll) (Q.Covered.free z17_21_24_llr)) (Q.Covered.free z17_21_24_lr)) (Q.Covered.split 2 (Q.Covered.free z17_21_24_rl) (Q.Covered.split 2 (Q.Covered.free z17_21_24_rrl) (Q.Covered.split 2 (Q.Covered.free z17_21_24_rrrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z17_21_24_rrrrllllll) (Q.Covered.free z17_21_24_rrrrlllllr)) (Q.Covered.free z17_21_24_rrrrllllr)) (Q.Covered.free z17_21_24_rrrrlllr)) (Q.Covered.free z17_21_24_rrrrllr)) (Q.Covered.free z17_21_24_rrrrlr)) (Q.Covered.free z17_21_24_rrrrr))))))
theorem z17_22_22_ok : Q.Covered grid (book g offers) (17,22,22) cube :=
  (Q.Covered.free z17_22_22_)
theorem z17_22_23_ok : Q.Covered grid (book g offers) (17,22,23) cube :=
  (Q.Covered.free z17_22_23_)
theorem z17_22_24_ok : Q.Covered grid (book g offers) (17,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_22_24_lll) (Q.Covered.free z17_22_24_llr)) (Q.Covered.split 2 (Q.Covered.free z17_22_24_lrl) (Q.Covered.free z17_22_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_22_24_rll) (Q.Covered.free z17_22_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z17_22_24_rrl) (Q.Covered.split 2 (Q.Covered.free z17_22_24_rrrl) (Q.Covered.free z17_22_24_rrrr)))))
theorem z17_23_23_ok : Q.Covered grid (book g offers) (17,23,23) cube :=
  (Q.Covered.free z17_23_23_)
theorem z17_23_24_ok : Q.Covered grid (book g offers) (17,23,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_23_24_lll) (Q.Covered.free z17_23_24_llr)) (Q.Covered.split 2 (Q.Covered.free z17_23_24_lrl) (Q.Covered.free z17_23_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z17_23_24_rll) (Q.Covered.free z17_23_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z17_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z17_23_24_rrrl) (Q.Covered.free z17_23_24_rrrr)))))
theorem z18_18_18_ok : Q.Covered grid (book g offers) (18,18,18) cube :=
  (Q.Covered.free z18_18_18_)
theorem z18_18_19_ok : Q.Covered grid (book g offers) (18,18,19) cube :=
  (Q.Covered.free z18_18_19_)
theorem z18_18_20_ok : Q.Covered grid (book g offers) (18,18,20) cube :=
  (Q.Covered.free z18_18_20_)
theorem z18_18_21_ok : Q.Covered grid (book g offers) (18,18,21) cube :=
  (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z18_18_21_ll) (Q.Covered.free z18_18_21_lr)) (Q.Covered.free z18_18_21_r))
theorem z18_18_22_ok : Q.Covered grid (book g offers) (18,18,22) cube :=
  (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z18_18_22_ll) (Q.Covered.free z18_18_22_lr)) (Q.Covered.free z18_18_22_r))
theorem z18_18_23_ok : Q.Covered grid (book g offers) (18,18,23) cube :=
  (Q.Covered.free z18_18_23_)
theorem z18_18_24_ok : Q.Covered grid (book g offers) (18,18,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_18_24_lll) (Q.Covered.free z18_18_24_llr)) (Q.Covered.split 2 (Q.Covered.free z18_18_24_lrl) (Q.Covered.free z18_18_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_18_24_rll) (Q.Covered.free z18_18_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z18_18_24_rrl) (Q.Covered.split 2 (Q.Covered.free z18_18_24_rrrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z18_18_24_rrrrlll) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z18_18_24_rrrrllrlll) (Q.Covered.free z18_18_24_rrrrllrllr)) (Q.Covered.free z18_18_24_rrrrllrlr)) (Q.Covered.free z18_18_24_rrrrllrr))) (Q.Covered.free z18_18_24_rrrrlr)) (Q.Covered.split 1 (Q.Covered.free z18_18_24_rrrrrl) (Q.Covered.split 2 (Q.Covered.free z18_18_24_rrrrrrl) (Q.Covered.free z18_18_24_rrrrrrr))))))))
theorem z18_19_19_ok : Q.Covered grid (book g offers) (18,19,19) cube :=
  (Q.Covered.free z18_19_19_)
theorem z18_19_20_ok : Q.Covered grid (book g offers) (18,19,20) cube :=
  (Q.Covered.free z18_19_20_)
theorem z18_19_21_ok : Q.Covered grid (book g offers) (18,19,21) cube :=
  (Q.Covered.free z18_19_21_)
theorem z18_19_22_ok : Q.Covered grid (book g offers) (18,19,22) cube :=
  (Q.Covered.free z18_19_22_)
theorem z18_19_23_ok : Q.Covered grid (book g offers) (18,19,23) cube :=
  (Q.Covered.free z18_19_23_)
theorem z18_19_24_ok : Q.Covered grid (book g offers) (18,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_19_24_lll) (Q.Covered.free z18_19_24_llr)) (Q.Covered.split 2 (Q.Covered.free z18_19_24_lrl) (Q.Covered.free z18_19_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_19_24_rll) (Q.Covered.free z18_19_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z18_19_24_rrl) (Q.Covered.split 2 (Q.Covered.free z18_19_24_rrrl) (Q.Covered.split 0 (Q.Covered.free z18_19_24_rrrrl) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z18_19_24_rrrrrll) (Q.Covered.free z18_19_24_rrrrrlr)) (Q.Covered.free z18_19_24_rrrrrr)))))))
theorem z18_20_20_ok : Q.Covered grid (book g offers) (18,20,20) cube :=
  (Q.Covered.free z18_20_20_)
theorem z18_20_21_ok : Q.Covered grid (book g offers) (18,20,21) cube :=
  (Q.Covered.free z18_20_21_)
theorem z18_20_22_ok : Q.Covered grid (book g offers) (18,20,22) cube :=
  (Q.Covered.free z18_20_22_)
theorem z18_20_23_ok : Q.Covered grid (book g offers) (18,20,23) cube :=
  (Q.Covered.free z18_20_23_)
theorem z18_20_24_ok : Q.Covered grid (book g offers) (18,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_20_24_lll) (Q.Covered.free z18_20_24_llr)) (Q.Covered.free z18_20_24_lr)) (Q.Covered.split 2 (Q.Covered.free z18_20_24_rl) (Q.Covered.split 2 (Q.Covered.free z18_20_24_rrl) (Q.Covered.free z18_20_24_rrr))))
theorem z18_21_21_ok : Q.Covered grid (book g offers) (18,21,21) cube :=
  (Q.Covered.free z18_21_21_)
theorem z18_21_22_ok : Q.Covered grid (book g offers) (18,21,22) cube :=
  (Q.Covered.free z18_21_22_)
theorem z18_21_23_ok : Q.Covered grid (book g offers) (18,21,23) cube :=
  (Q.Covered.free z18_21_23_)
theorem z18_21_24_ok : Q.Covered grid (book g offers) (18,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_21_24_lll) (Q.Covered.free z18_21_24_llr)) (Q.Covered.free z18_21_24_lr)) (Q.Covered.split 2 (Q.Covered.free z18_21_24_rl) (Q.Covered.split 2 (Q.Covered.free z18_21_24_rrl) (Q.Covered.split 2 (Q.Covered.free z18_21_24_rrrl) (Q.Covered.split 0 (Q.Covered.free z18_21_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z18_21_24_rrrrrl) (Q.Covered.free z18_21_24_rrrrrr)))))))
theorem z18_22_22_ok : Q.Covered grid (book g offers) (18,22,22) cube :=
  (Q.Covered.free z18_22_22_)
theorem z18_22_23_ok : Q.Covered grid (book g offers) (18,22,23) cube :=
  (Q.Covered.free z18_22_23_)
theorem z18_22_24_ok : Q.Covered grid (book g offers) (18,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_22_24_lll) (Q.Covered.free z18_22_24_llr)) (Q.Covered.split 2 (Q.Covered.free z18_22_24_lrl) (Q.Covered.free z18_22_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_22_24_rll) (Q.Covered.free z18_22_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z18_22_24_rrl) (Q.Covered.split 2 (Q.Covered.free z18_22_24_rrrl) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z18_22_24_rrrrll) (Q.Covered.split 2 (Q.Covered.free z18_22_24_rrrrlrl) (Q.Covered.free z18_22_24_rrrrlrr))) (Q.Covered.split 0 (Q.Covered.free z18_22_24_rrrrrl) (Q.Covered.split 2 (Q.Covered.free z18_22_24_rrrrrrl) (Q.Covered.split 1 (Q.Covered.free z18_22_24_rrrrrrrl) (Q.Covered.split 0 (Q.Covered.free z18_22_24_rrrrrrrrl) (Q.Covered.split 2 (Q.Covered.free z18_22_24_rrrrrrrrrl) (Q.Covered.free z18_22_24_rrrrrrrrrr)))))))))))
theorem z18_23_23_ok : Q.Covered grid (book g offers) (18,23,23) cube :=
  (Q.Covered.free z18_23_23_)
theorem z18_23_24_ok : Q.Covered grid (book g offers) (18,23,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_23_24_lll) (Q.Covered.free z18_23_24_llr)) (Q.Covered.split 2 (Q.Covered.free z18_23_24_lrl) (Q.Covered.free z18_23_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z18_23_24_rll) (Q.Covered.free z18_23_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z18_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z18_23_24_rrrl) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z18_23_24_rrrrll) (Q.Covered.split 2 (Q.Covered.free z18_23_24_rrrrlrl) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z18_23_24_rrrrlrrll) (Q.Covered.split 2 (Q.Covered.free z18_23_24_rrrrlrrlrl) (Q.Covered.free z18_23_24_rrrrlrrlrr))) (Q.Covered.free z18_23_24_rrrrlrrr)))) (Q.Covered.free z18_23_24_rrrrr))))))
theorem z19_19_19_ok : Q.Covered grid (book g offers) (19,19,19) cube :=
  (Q.Covered.free z19_19_19_)
theorem z19_19_20_ok : Q.Covered grid (book g offers) (19,19,20) cube :=
  (Q.Covered.free z19_19_20_)
theorem z19_19_21_ok : Q.Covered grid (book g offers) (19,19,21) cube :=
  (Q.Covered.free z19_19_21_)
theorem z19_19_22_ok : Q.Covered grid (book g offers) (19,19,22) cube :=
  (Q.Covered.free z19_19_22_)
theorem z19_19_23_ok : Q.Covered grid (book g offers) (19,19,23) cube :=
  (Q.Covered.free z19_19_23_)
theorem z19_19_24_ok : Q.Covered grid (book g offers) (19,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z19_19_24_lll) (Q.Covered.free z19_19_24_llr)) (Q.Covered.free z19_19_24_lr)) (Q.Covered.split 2 (Q.Covered.free z19_19_24_rl) (Q.Covered.split 2 (Q.Covered.free z19_19_24_rrl) (Q.Covered.split 2 (Q.Covered.free z19_19_24_rrrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z19_19_24_rrrrlll) (Q.Covered.free z19_19_24_rrrrllr)) (Q.Covered.free z19_19_24_rrrrlr)) (Q.Covered.free z19_19_24_rrrrr))))))
theorem z19_20_20_ok : Q.Covered grid (book g offers) (19,20,20) cube :=
  (Q.Covered.free z19_20_20_)
theorem z19_20_21_ok : Q.Covered grid (book g offers) (19,20,21) cube :=
  (Q.Covered.free z19_20_21_)
theorem z19_20_22_ok : Q.Covered grid (book g offers) (19,20,22) cube :=
  (Q.Covered.free z19_20_22_)
theorem z19_20_23_ok : Q.Covered grid (book g offers) (19,20,23) cube :=
  (Q.Covered.free z19_20_23_)
theorem z19_20_24_ok : Q.Covered grid (book g offers) (19,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z19_20_24_lll) (Q.Covered.free z19_20_24_llr)) (Q.Covered.free z19_20_24_lr)) (Q.Covered.split 2 (Q.Covered.free z19_20_24_rl) (Q.Covered.split 2 (Q.Covered.free z19_20_24_rrl) (Q.Covered.free z19_20_24_rrr))))
theorem z19_21_21_ok : Q.Covered grid (book g offers) (19,21,21) cube :=
  (Q.Covered.free z19_21_21_)
theorem z19_21_22_ok : Q.Covered grid (book g offers) (19,21,22) cube :=
  (Q.Covered.free z19_21_22_)
theorem z19_21_23_ok : Q.Covered grid (book g offers) (19,21,23) cube :=
  (Q.Covered.free z19_21_23_)
theorem z19_21_24_ok : Q.Covered grid (book g offers) (19,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z19_21_24_ll) (Q.Covered.free z19_21_24_lr)) (Q.Covered.split 2 (Q.Covered.free z19_21_24_rl) (Q.Covered.split 2 (Q.Covered.free z19_21_24_rrl) (Q.Covered.split 2 (Q.Covered.free z19_21_24_rrrl) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z19_21_24_rrrrll) (Q.Covered.free z19_21_24_rrrrlr)) (Q.Covered.free z19_21_24_rrrrr))))))
theorem z19_22_22_ok : Q.Covered grid (book g offers) (19,22,22) cube :=
  (Q.Covered.free z19_22_22_)
theorem z19_22_23_ok : Q.Covered grid (book g offers) (19,22,23) cube :=
  (Q.Covered.free z19_22_23_)
theorem z19_22_24_ok : Q.Covered grid (book g offers) (19,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z19_22_24_lll) (Q.Covered.free z19_22_24_llr)) (Q.Covered.split 2 (Q.Covered.free z19_22_24_lrl) (Q.Covered.free z19_22_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z19_22_24_rll) (Q.Covered.free z19_22_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z19_22_24_rrl) (Q.Covered.split 2 (Q.Covered.free z19_22_24_rrrl) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z19_22_24_rrrrll) (Q.Covered.free z19_22_24_rrrrlr)) (Q.Covered.split 2 (Q.Covered.free z19_22_24_rrrrrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z19_22_24_rrrrrrll) (Q.Covered.split 2 (Q.Covered.free z19_22_24_rrrrrrlrl) (Q.Covered.free z19_22_24_rrrrrrlrr))) (Q.Covered.split 2 (Q.Covered.free z19_22_24_rrrrrrrl) (Q.Covered.free z19_22_24_rrrrrrrr)))))))))
theorem z19_23_23_ok : Q.Covered grid (book g offers) (19,23,23) cube :=
  (Q.Covered.free z19_23_23_)
theorem z19_23_24_ok : Q.Covered grid (book g offers) (19,23,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z19_23_24_lll) (Q.Covered.free z19_23_24_llr)) (Q.Covered.split 2 (Q.Covered.free z19_23_24_lrl) (Q.Covered.free z19_23_24_lrr))) (Q.Covered.split 2 (Q.Covered.free z19_23_24_rl) (Q.Covered.split 2 (Q.Covered.free z19_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z19_23_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z19_23_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z19_23_24_rrrrrl) (Q.Covered.free z19_23_24_rrrrrr)))))))
theorem z20_20_20_ok : Q.Covered grid (book g offers) (20,20,20) cube :=
  (Q.Covered.free z20_20_20_)
theorem z20_20_21_ok : Q.Covered grid (book g offers) (20,20,21) cube :=
  (Q.Covered.free z20_20_21_)
theorem z20_20_22_ok : Q.Covered grid (book g offers) (20,20,22) cube :=
  (Q.Covered.free z20_20_22_)
theorem z20_20_23_ok : Q.Covered grid (book g offers) (20,20,23) cube :=
  (Q.Covered.free z20_20_23_)
theorem z20_20_24_ok : Q.Covered grid (book g offers) (20,20,24) cube :=
  (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_llll) (Q.Covered.free z20_20_24_lllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_llrl) (Q.Covered.split 2 (Q.Covered.free z20_20_24_llrrl) (Q.Covered.free z20_20_24_llrrr)))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrlll) (Q.Covered.free z20_20_24_lrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrlrl) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrlrrl) (Q.Covered.free z20_20_24_lrlrrr)))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrlll) (Q.Covered.free z20_20_24_lrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrlrl) (Q.Covered.free z20_20_24_lrrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrlll) (Q.Covered.free z20_20_24_lrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrlrl) (Q.Covered.free z20_20_24_lrrrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrlll) (Q.Covered.free z20_20_24_lrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrlrl) (Q.Covered.free z20_20_24_lrrrrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrlll) (Q.Covered.free z20_20_24_lrrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrlrl) (Q.Covered.free z20_20_24_lrrrrrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrlll) (Q.Covered.free z20_20_24_lrrrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrlrl) (Q.Covered.free z20_20_24_lrrrrrrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrlll) (Q.Covered.free z20_20_24_lrrrrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrlrl) (Q.Covered.free z20_20_24_lrrrrrrrlrr))) (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrllllll) (Q.Covered.free z20_20_24_lrrrrrrrrlllllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrllllrl) (Q.Covered.free z20_20_24_lrrrrrrrrllllrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrlllrlll) (Q.Covered.free z20_20_24_lrrrrrrrrlllrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrlllrlrl) (Q.Covered.free z20_20_24_lrrrrrrrrlllrlrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrlllrrll) (Q.Covered.free z20_20_24_lrrrrrrrrlllrrlr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrlllrrrl) (Q.Covered.free z20_20_24_lrrrrrrrrlllrrrr))))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrllrll) (Q.Covered.free z20_20_24_lrrrrrrrrllrlr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrllrrl) (Q.Covered.free z20_20_24_lrrrrrrrrllrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrlrll) (Q.Covered.free z20_20_24_lrrrrrrrrlrlr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrlrrl) (Q.Covered.free z20_20_24_lrrrrrrrrlrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrrll) (Q.Covered.free z20_20_24_lrrrrrrrrrlr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_lrrrrrrrrrrl) (Q.Covered.free z20_20_24_lrrrrrrrrrrr)))))))))))) (Q.Covered.split 1 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rllll) (Q.Covered.free z20_20_24_rlllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rllrl) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rllrrl) (Q.Covered.free z20_20_24_rllrrr)))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrlll) (Q.Covered.free z20_20_24_rlrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrlrl) (Q.Covered.free z20_20_24_rlrlrr))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrlll) (Q.Covered.free z20_20_24_rlrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrlrl) (Q.Covered.free z20_20_24_rlrrlrr))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrlll) (Q.Covered.free z20_20_24_rlrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrlrl) (Q.Covered.free z20_20_24_rlrrrlrr))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrlll) (Q.Covered.free z20_20_24_rlrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrlrl) (Q.Covered.free z20_20_24_rlrrrrlrr))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrlll) (Q.Covered.free z20_20_24_rlrrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrlrl) (Q.Covered.free z20_20_24_rlrrrrrlrr))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrlll) (Q.Covered.free z20_20_24_rlrrrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrlrl) (Q.Covered.free z20_20_24_rlrrrrrrlrr))) (Q.Covered.split 1 (Q.Covered.split 1 (Q.Covered.split 1 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrllllll) (Q.Covered.free z20_20_24_rlrrrrrrrlllllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrllllrl) (Q.Covered.free z20_20_24_rlrrrrrrrllllrr))) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrlllrlll) (Q.Covered.free z20_20_24_rlrrrrrrrlllrllr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrlllrlrl) (Q.Covered.free z20_20_24_rlrrrrrrrlllrlrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrlllrrll) (Q.Covered.free z20_20_24_rlrrrrrrrlllrrlr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrlllrrrl) (Q.Covered.free z20_20_24_rlrrrrrrrlllrrrr))))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrllrll) (Q.Covered.free z20_20_24_rlrrrrrrrllrlr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrllrrl) (Q.Covered.free z20_20_24_rlrrrrrrrllrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrlrll) (Q.Covered.free z20_20_24_rlrrrrrrrlrlr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrlrrl) (Q.Covered.free z20_20_24_rlrrrrrrrlrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrrll) (Q.Covered.free z20_20_24_rlrrrrrrrrlr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rlrrrrrrrrrl) (Q.Covered.free z20_20_24_rlrrrrrrrrrr))))))))))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_20_24_rrll) (Q.Covered.free z20_20_24_rrlr)) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z20_20_24_rrrrl) (Q.Covered.free z20_20_24_rrrrr))))))
def keys049 : List Index := [(16,21,24),(16,22,22),(16,22,23),(16,22,24),(16,23,23),(16,23,24),(17,17,17),(17,17,18),(17,17,19),(17,17,20),(17,17,21),(17,17,22),(17,17,23),(17,17,24),(17,18,18),(17,18,19),(17,18,20),(17,18,21),(17,18,22),(17,18,23),(17,18,24),(17,19,19),(17,19,20),(17,19,21),(17,19,22),(17,19,23),(17,19,24),(17,20,20),(17,20,21),(17,20,22),(17,20,23),(17,20,24),(17,21,21),(17,21,22),(17,21,23),(17,21,24),(17,22,22),(17,22,23),(17,22,24),(17,23,23),(17,23,24),(18,18,18),(18,18,19),(18,18,20),(18,18,21),(18,18,22),(18,18,23),(18,18,24),(18,19,19),(18,19,20),(18,19,21),(18,19,22),(18,19,23),(18,19,24),(18,20,20),(18,20,21),(18,20,22),(18,20,23),(18,20,24),(18,21,21),(18,21,22),(18,21,23),(18,21,24),(18,22,22),(18,22,23),(18,22,24),(18,23,23),(18,23,24),(19,19,19),(19,19,20),(19,19,21),(19,19,22),(19,19,23),(19,19,24),(19,20,20),(19,20,21),(19,20,22),(19,20,23),(19,20,24),(19,21,21),(19,21,22),(19,21,23),(19,21,24),(19,22,22),(19,22,23),(19,22,24),(19,23,23),(19,23,24),(20,20,20),(20,20,21),(20,20,22),(20,20,23),(20,20,24)]
theorem ok049 : ∀ r ∈ keys049, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z16_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z16_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z16_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z16_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z16_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z16_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z17_17_17_ok g,
  List.forall_mem_cons.mpr ⟨z17_17_18_ok g,
  List.forall_mem_cons.mpr ⟨z17_17_19_ok g,
  List.forall_mem_cons.mpr ⟨z17_17_20_ok g,
  List.forall_mem_cons.mpr ⟨z17_17_21_ok g,
  List.forall_mem_cons.mpr ⟨z17_17_22_ok g,
  List.forall_mem_cons.mpr ⟨z17_17_23_ok g,
  List.forall_mem_cons.mpr ⟨z17_17_24_ok g,
  List.forall_mem_cons.mpr ⟨z17_18_18_ok g,
  List.forall_mem_cons.mpr ⟨z17_18_19_ok g,
  List.forall_mem_cons.mpr ⟨z17_18_20_ok g,
  List.forall_mem_cons.mpr ⟨z17_18_21_ok g,
  List.forall_mem_cons.mpr ⟨z17_18_22_ok g,
  List.forall_mem_cons.mpr ⟨z17_18_23_ok g,
  List.forall_mem_cons.mpr ⟨z17_18_24_ok g,
  List.forall_mem_cons.mpr ⟨z17_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z17_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z17_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z17_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z17_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z17_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z17_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z17_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z17_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z17_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z17_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z17_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z17_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z17_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z17_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z17_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z17_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z17_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z17_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z17_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z18_18_18_ok g,
  List.forall_mem_cons.mpr ⟨z18_18_19_ok g,
  List.forall_mem_cons.mpr ⟨z18_18_20_ok g,
  List.forall_mem_cons.mpr ⟨z18_18_21_ok g,
  List.forall_mem_cons.mpr ⟨z18_18_22_ok g,
  List.forall_mem_cons.mpr ⟨z18_18_23_ok g,
  List.forall_mem_cons.mpr ⟨z18_18_24_ok g,
  List.forall_mem_cons.mpr ⟨z18_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z18_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z18_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z18_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z18_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z18_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z18_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z18_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z18_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z18_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z18_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z18_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z18_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z18_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z18_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z18_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z18_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z18_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z18_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z18_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z19_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z19_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z19_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z19_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z19_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z19_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z19_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z19_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z19_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z19_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z19_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z19_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z19_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z19_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z19_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z19_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z19_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z19_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z19_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z19_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z20_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z20_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z20_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z20_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z20_20_24_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
