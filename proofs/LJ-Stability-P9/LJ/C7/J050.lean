import LJ.C7.Offers
import LJ.C7.F138
import LJ.C7.F139
import LJ.C7.F140

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
theorem z20_21_21_ok : Q.Covered grid (book g offers) (20,21,21) cube :=
  (Q.Covered.free z20_21_21_)
theorem z20_21_22_ok : Q.Covered grid (book g offers) (20,21,22) cube :=
  (Q.Covered.free z20_21_22_)
theorem z20_21_23_ok : Q.Covered grid (book g offers) (20,21,23) cube :=
  (Q.Covered.free z20_21_23_)
theorem z20_21_24_ok : Q.Covered grid (book g offers) (20,21,24) cube :=
  (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_llll) (Q.Covered.free z20_21_24_lllr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_llrl) (Q.Covered.split 2 (Q.Covered.free z20_21_24_llrrl) (Q.Covered.free z20_21_24_llrrr)))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrlll) (Q.Covered.free z20_21_24_lrllr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrlrl) (Q.Covered.free z20_21_24_lrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrlll) (Q.Covered.free z20_21_24_lrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrlrl) (Q.Covered.free z20_21_24_lrrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrlll) (Q.Covered.free z20_21_24_lrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrlrl) (Q.Covered.free z20_21_24_lrrrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrlll) (Q.Covered.free z20_21_24_lrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrlrl) (Q.Covered.free z20_21_24_lrrrrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrlll) (Q.Covered.free z20_21_24_lrrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrlrl) (Q.Covered.free z20_21_24_lrrrrrlrr))) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrlll) (Q.Covered.free z20_21_24_lrrrrrrllr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrlrl) (Q.Covered.free z20_21_24_lrrrrrrlrr))) (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrrlllll) (Q.Covered.free z20_21_24_lrrrrrrrllllr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrrlllrl) (Q.Covered.free z20_21_24_lrrrrrrrlllrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrrllrll) (Q.Covered.free z20_21_24_lrrrrrrrllrlr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrrllrrl) (Q.Covered.free z20_21_24_lrrrrrrrllrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrrlrll) (Q.Covered.free z20_21_24_lrrrrrrrlrlr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrrlrrl) (Q.Covered.free z20_21_24_lrrrrrrrlrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrrrll) (Q.Covered.free z20_21_24_lrrrrrrrrlr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_lrrrrrrrrrl) (Q.Covered.free z20_21_24_lrrrrrrrrrr))))))))))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_21_24_rlll) (Q.Covered.free z20_21_24_rllr)) (Q.Covered.free z20_21_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z20_21_24_rrl) (Q.Covered.split 2 (Q.Covered.free z20_21_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z20_21_24_rrrrl) (Q.Covered.free z20_21_24_rrrrr))))))
theorem z20_22_22_ok : Q.Covered grid (book g offers) (20,22,22) cube :=
  (Q.Covered.free z20_22_22_)
theorem z20_22_23_ok : Q.Covered grid (book g offers) (20,22,23) cube :=
  (Q.Covered.free z20_22_23_)
theorem z20_22_24_ok : Q.Covered grid (book g offers) (20,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z20_22_24_lll) (Q.Covered.split 2 (Q.Covered.free z20_22_24_llrl) (Q.Covered.free z20_22_24_llrr))) (Q.Covered.free z20_22_24_lr)) (Q.Covered.split 2 (Q.Covered.free z20_22_24_rl) (Q.Covered.split 2 (Q.Covered.free z20_22_24_rrl) (Q.Covered.split 2 (Q.Covered.free z20_22_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z20_22_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z20_22_24_rrrrrl) (Q.Covered.free z20_22_24_rrrrrr)))))))
theorem z20_23_23_ok : Q.Covered grid (book g offers) (20,23,23) cube :=
  (Q.Covered.free z20_23_23_)
theorem z20_23_24_ok : Q.Covered grid (book g offers) (20,23,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z20_23_24_ll) (Q.Covered.free z20_23_24_lr)) (Q.Covered.split 2 (Q.Covered.free z20_23_24_rl) (Q.Covered.split 2 (Q.Covered.free z20_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z20_23_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z20_23_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z20_23_24_rrrrrl) (Q.Covered.free z20_23_24_rrrrrr)))))))
theorem z21_21_21_ok : Q.Covered grid (book g offers) (21,21,21) cube :=
  (Q.Covered.free z21_21_21_)
theorem z21_21_22_ok : Q.Covered grid (book g offers) (21,21,22) cube :=
  (Q.Covered.free z21_21_22_)
theorem z21_21_23_ok : Q.Covered grid (book g offers) (21,21,23) cube :=
  (Q.Covered.free z21_21_23_)
theorem z21_21_24_ok : Q.Covered grid (book g offers) (21,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z21_21_24_lllll) (Q.Covered.free z21_21_24_llllr)) (Q.Covered.free z21_21_24_lllr)) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z21_21_24_llrll) (Q.Covered.free z21_21_24_llrlr)) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z21_21_24_llrrll) (Q.Covered.free z21_21_24_llrrlr)) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z21_21_24_llrrrll) (Q.Covered.free z21_21_24_llrrrlr)) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z21_21_24_llrrrrll) (Q.Covered.free z21_21_24_llrrrrlr)) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z21_21_24_llrrrrrll) (Q.Covered.free z21_21_24_llrrrrrlr)) (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z21_21_24_llrrrrrrlll) (Q.Covered.free z21_21_24_llrrrrrrllr)) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z21_21_24_llrrrrrrlrll) (Q.Covered.free z21_21_24_llrrrrrrlrlr)) (Q.Covered.split 2 (Q.Covered.free z21_21_24_llrrrrrrlrrl) (Q.Covered.free z21_21_24_llrrrrrrlrrr)))) (Q.Covered.split 2 (Q.Covered.free z21_21_24_llrrrrrrrl) (Q.Covered.free z21_21_24_llrrrrrrrr))))))))) (Q.Covered.split 1 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrllll) (Q.Covered.free z21_21_24_lrlllr)) (Q.Covered.free z21_21_24_lrllr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrlrll) (Q.Covered.free z21_21_24_lrlrlr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrlrrll) (Q.Covered.free z21_21_24_lrlrrlr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrlrrrll) (Q.Covered.free z21_21_24_lrlrrrlr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrlrrrrll) (Q.Covered.free z21_21_24_lrlrrrrlr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrlrrrrrll) (Q.Covered.free z21_21_24_lrlrrrrrlr)) (Q.Covered.split 1 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrlrrrrrrlll) (Q.Covered.free z21_21_24_lrlrrrrrrllr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrlrrrrrrlrll) (Q.Covered.free z21_21_24_lrlrrrrrrlrlr)) (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrlrrrrrrlrrl) (Q.Covered.free z21_21_24_lrlrrrrrrlrrr)))) (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrlrrrrrrrl) (Q.Covered.free z21_21_24_lrlrrrrrrrr))))))))) (Q.Covered.split 2 (Q.Covered.free z21_21_24_lrrl) (Q.Covered.free z21_21_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.free z21_21_24_rlll) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z21_21_24_rllrll) (Q.Covered.free z21_21_24_rllrlr)) (Q.Covered.free z21_21_24_rllrr))) (Q.Covered.free z21_21_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z21_21_24_rrl) (Q.Covered.split 2 (Q.Covered.free z21_21_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z21_21_24_rrrrl) (Q.Covered.free z21_21_24_rrrrr))))))
theorem z21_22_22_ok : Q.Covered grid (book g offers) (21,22,22) cube :=
  (Q.Covered.free z21_22_22_)
theorem z21_22_23_ok : Q.Covered grid (book g offers) (21,22,23) cube :=
  (Q.Covered.free z21_22_23_)
theorem z21_22_24_ok : Q.Covered grid (book g offers) (21,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z21_22_24_lllll) (Q.Covered.free z21_22_24_llllr)) (Q.Covered.free z21_22_24_lllr)) (Q.Covered.split 2 (Q.Covered.free z21_22_24_llrl) (Q.Covered.free z21_22_24_llrr))) (Q.Covered.free z21_22_24_lr)) (Q.Covered.split 2 (Q.Covered.free z21_22_24_rl) (Q.Covered.split 2 (Q.Covered.free z21_22_24_rrl) (Q.Covered.split 2 (Q.Covered.free z21_22_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z21_22_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z21_22_24_rrrrrl) (Q.Covered.free z21_22_24_rrrrrr)))))))
theorem z21_23_23_ok : Q.Covered grid (book g offers) (21,23,23) cube :=
  (Q.Covered.free z21_23_23_)
theorem z21_23_24_ok : Q.Covered grid (book g offers) (21,23,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z21_23_24_lll) (Q.Covered.free z21_23_24_llr)) (Q.Covered.free z21_23_24_lr)) (Q.Covered.split 2 (Q.Covered.free z21_23_24_rl) (Q.Covered.split 2 (Q.Covered.free z21_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z21_23_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z21_23_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z21_23_24_rrrrrl) (Q.Covered.free z21_23_24_rrrrrr)))))))
theorem z22_22_22_ok : Q.Covered grid (book g offers) (22,22,22) cube :=
  (Q.Covered.free z22_22_22_)
theorem z22_22_23_ok : Q.Covered grid (book g offers) (22,22,23) cube :=
  (Q.Covered.free z22_22_23_)
theorem z22_22_24_ok : Q.Covered grid (book g offers) (22,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z22_22_24_lll) (Q.Covered.split 2 (Q.Covered.free z22_22_24_llrl) (Q.Covered.free z22_22_24_llrr))) (Q.Covered.split 2 (Q.Covered.free z22_22_24_lrl) (Q.Covered.free z22_22_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z22_22_24_rll) (Q.Covered.free z22_22_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z22_22_24_rrl) (Q.Covered.split 2 (Q.Covered.free z22_22_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z22_22_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z22_22_24_rrrrrl) (Q.Covered.free z22_22_24_rrrrrr)))))))
theorem z22_23_23_ok : Q.Covered grid (book g offers) (22,23,23) cube :=
  (Q.Covered.free z22_23_23_)
theorem z22_23_24_ok : Q.Covered grid (book g offers) (22,23,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z22_23_24_lll) (Q.Covered.free z22_23_24_llr)) (Q.Covered.split 2 (Q.Covered.free z22_23_24_lrl) (Q.Covered.free z22_23_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z22_23_24_rll) (Q.Covered.free z22_23_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z22_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z22_23_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z22_23_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z22_23_24_rrrrrl) (Q.Covered.free z22_23_24_rrrrrr)))))))
theorem z23_23_23_ok : Q.Covered grid (book g offers) (23,23,23) cube :=
  (Q.Covered.free z23_23_23_)
theorem z23_23_24_ok : Q.Covered grid (book g offers) (23,23,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z23_23_24_lll) (Q.Covered.free z23_23_24_llr)) (Q.Covered.split 2 (Q.Covered.free z23_23_24_lrl) (Q.Covered.free z23_23_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z23_23_24_rll) (Q.Covered.free z23_23_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z23_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z23_23_24_rrrl) (Q.Covered.split 2 (Q.Covered.free z23_23_24_rrrrl) (Q.Covered.free z23_23_24_rrrrr))))))
def keys050 : List Index := [(20,21,21),(20,21,22),(20,21,23),(20,21,24),(20,22,22),(20,22,23),(20,22,24),(20,23,23),(20,23,24),(21,21,21),(21,21,22),(21,21,23),(21,21,24),(21,22,22),(21,22,23),(21,22,24),(21,23,23),(21,23,24),(22,22,22),(22,22,23),(22,22,24),(22,23,23),(22,23,24),(23,23,23),(23,23,24)]
theorem ok050 : ∀ r ∈ keys050, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z20_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z20_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z20_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z20_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z20_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z20_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z20_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z20_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z20_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z21_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z21_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z21_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z21_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z21_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z21_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z21_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z21_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z21_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z22_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z22_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z22_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z22_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z22_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z23_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z23_23_24_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
