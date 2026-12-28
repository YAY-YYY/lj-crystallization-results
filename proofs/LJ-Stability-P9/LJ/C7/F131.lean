import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z16_17_24_ll : Q.admits grid (16,17,24) (⟨1094,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_17_24_lrll : Q.admits grid (16,17,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_17_24_lrlr : Q.admits grid (16,17,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_17_24_lrrl : Q.admits grid (16,17,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_17_24_lrrr : Q.admits grid (16,17,24) (⟨1145,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_17_24_rll : Q.admits grid (16,17,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_17_24_rlrl : Q.admits grid (16,17,24) (⟨1149,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_17_24_rlrr : Q.admits grid (16,17,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_17_24_rrl : Q.admits grid (16,17,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_17_24_rrrl : Q.admits grid (16,17,24) (⟨1154,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_17_24_rrrrll : Q.admits grid (16,17,24) (⟨1196,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_17_24_rrrrlrl : Q.admits grid (16,17,24) (⟨1218,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z16_17_24_rrrrlrrb : Bill := [⟨⟨19200243,37445088,46475765,65600466,38682759,57556072,65958281,85711450⟩,⟨88448763379207,100049708456850,87527641745297,99688041066849,88307487054987,100308042306851,87386365421078,99946374916850⟩⟩]
theorem z16_17_24_rrrrlrr : Q.admits grid (16,17,24) (⟨1219,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 z16_17_24_rrrrlrrb = true := by decide +kernel
theorem z16_17_24_rrrrr : Q.admits grid (16,17,24) (⟨1176,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_18_18_ : Q.admits grid (16,18,18) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_18_19_ : Q.admits grid (16,18,19) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_18_20_ : Q.admits grid (16,18,20) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_18_21_l : Q.admits grid (16,18,21) (⟨850,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_21_r : Q.admits grid (16,18,21) (⟨850,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_18_22_l : Q.admits grid (16,18,22) (⟨852,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_22_r : Q.admits grid (16,18,22) (⟨852,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_18_23_l : Q.admits grid (16,18,23) (⟨854,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_23_r : Q.admits grid (16,18,23) (⟨856,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_18_24_ll : Q.admits grid (16,18,24) (⟨1095,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_24_lrl : Q.admits grid (16,18,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_24_lrrl : Q.admits grid (16,18,24) (⟨1145,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_24_lrrr : Q.admits grid (16,18,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_18_24_rl : Q.admits grid (16,18,24) (⟨1108,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_24_rrl : Q.admits grid (16,18,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_24_rrrl : Q.admits grid (16,18,24) (⟨1155,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_24_rrrrl : Q.admits grid (16,18,24) (⟨1177,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_24_rrrrrl : Q.admits grid (16,18,24) (⟨1198,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_18_24_rrrrrr : Q.admits grid (16,18,24) (⟨1198,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_19_19_ : Q.admits grid (16,19,19) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_19_20_ : Q.admits grid (16,19,20) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_19_21_ : Q.admits grid (16,19,21) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_19_22_ : Q.admits grid (16,19,22) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_19_23_l : Q.admits grid (16,19,23) (⟨854,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
def z16_19_23_rb : Bill := [⟨⟨57386,3753065,57386,3753065,57386,3753065,57386,3753065⟩,⟨3830784087639,4497365429094,1963047271074,2712380782003,3274409548721,3970899769229,1436493210560,2207126554438⟩⟩,⟨⟨479033029,31328760131,479033029,31328760131,479033029,31328760131,479033029,31328760131⟩,⟨2870048632099,2926033742515,2986656974559,3104706282013,2111140850904,2189557645886,2250114577368,2384138777535⟩⟩]
theorem z16_19_23_r : Q.admits grid (16,19,23) (⟨855,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z16_19_23_rb = true := by decide +kernel
theorem z16_19_24_ll : Q.admits grid (16,19,24) (⟨1096,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_19_24_lrl : Q.admits grid (16,19,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_19_24_lrr : Q.admits grid (16,19,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rl : Q.admits grid (16,19,24) (⟨1109,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rrl : Q.admits grid (16,19,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rrrl : Q.admits grid (16,19,24) (⟨1156,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rrrrll : Q.admits grid (16,19,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rrrrlr : Q.admits grid (16,19,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rrrrrll : Q.admits grid (16,19,24) (⟨1219,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rrrrrlrl : Q.admits grid (16,19,24) (⟨1241,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rrrrrlrrl : Q.admits grid (16,19,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rrrrrlrrr : Q.admits grid (16,19,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_19_24_rrrrrr : Q.admits grid (16,19,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_20_20_ : Q.admits grid (16,20,20) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_20_21_ : Q.admits grid (16,20,21) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_20_22_ : Q.admits grid (16,20,22) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_20_23_l : Q.admits grid (16,20,23) (⟨854,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
def z16_20_23_rb : Bill := [⟨⟨57386,3753065,57386,3753065,57386,3753065,57386,3753065⟩,⟨1963047271074,2712380782003,527739737091,1333539256531,1436493210560,2207126554438,24751338673,846339563728⟩⟩,⟨⟨479033029,31328760131,479033029,31328760131,479033029,31328760131,479033029,31328760131⟩,⟨2986656974559,3104706282013,2959586469457,3119985331013,2250114577368,2384138777535,2240718338753,2412958742864⟩⟩]
theorem z16_20_23_r : Q.admits grid (16,20,23) (⟨855,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z16_20_23_rb = true := by decide +kernel
theorem z16_20_24_ll : Q.admits grid (16,20,24) (⟨1097,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_20_24_lr : Q.admits grid (16,20,24) (⟨1104,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rl : Q.admits grid (16,20,24) (⟨1110,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrll : Q.admits grid (16,20,24) (⟨1155,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrlrl : Q.admits grid (16,20,24) (⟨1177,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrlrr : Q.admits grid (16,20,24) (⟨1177,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrrl : Q.admits grid (16,20,24) (⟨1157,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrrrll : Q.admits grid (16,20,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrrrlrll : Q.admits grid (16,20,24) (⟨1242,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrrrlrlr : Q.admits grid (16,20,24) (⟨1242,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrrrlrrl : Q.admits grid (16,20,24) (⟨1242,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrrrlrrr : Q.admits grid (16,20,24) (⟨1243,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_20_24_rrrrr : Q.admits grid (16,20,24) (⟨1179,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z16_21_21_ : Q.admits grid (16,21,21) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_21_22_ : Q.admits grid (16,21,22) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z16_21_23_ : Q.admits grid (16,21,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
