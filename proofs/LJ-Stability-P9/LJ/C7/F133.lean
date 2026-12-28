import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z17_18_24_ll : Q.admits grid (17,18,24) (⟨1098,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_lrl : Q.admits grid (17,18,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_lrrl : Q.admits grid (17,18,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_lrrr : Q.admits grid (17,18,24) (⟨1149,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rll : Q.admits grid (17,18,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rlr : Q.admits grid (17,18,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrl : Q.admits grid (17,18,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrl : Q.admits grid (17,18,24) (⟨1158,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrll : Q.admits grid (17,18,24) (⟨1200,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrlrl : Q.admits grid (17,18,24) (⟨1221,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrlrrll : Q.admits grid (17,18,24) (⟨1264,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrlrrlrl : Q.admits grid (17,18,24) (⟨1285,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrlrrlrr : Q.admits grid (17,18,24) (⟨1285,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrlrrr : Q.admits grid (17,18,24) (⟨1243,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrll : Q.admits grid (17,18,24) (⟨1221,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrlrl : Q.admits grid (17,18,24) (⟨1243,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrlrrll : Q.admits grid (17,18,24) (⟨1284,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrlrrlr : Q.admits grid (17,18,24) (⟨1285,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrlrrrl : Q.admits grid (17,18,24) (⟨1285,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrlrrrr : Q.admits grid (17,18,24) (⟨1285,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrrl : Q.admits grid (17,18,24) (⟨1221,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrrrl : Q.admits grid (17,18,24) (⟨1243,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrrrrll : Q.admits grid (17,18,24) (⟨1285,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrrrrlr : Q.admits grid (17,18,24) (⟨1285,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_18_24_rrrrrrrrr : Q.admits grid (17,18,24) (⟨1264,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_19_ : Q.admits grid (17,19,19) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_19_20_ : Q.admits grid (17,19,20) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_19_21_ : Q.admits grid (17,19,21) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_19_22_ : Q.admits grid (17,19,22) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_19_23_l : Q.admits grid (17,19,23) (⟨855,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
def z17_19_23_rb : Bill := [⟨⟨57386,3753065,57386,3753065,57386,3753065,57386,3753065⟩,⟨3274409548721,3970899769229,1436493210560,2207126554438,2270548376088,3009244193748,479906431709,1281353113429⟩⟩,⟨⟨479033029,31328760131,479033029,31328760131,479033029,31328760131,479033029,31328760131⟩,⟨2111140850904,2189557645886,2250114577368,2384138777535,860244391899,970315420413,1034673953650,1191808183238⟩⟩]
theorem z17_19_23_r : Q.admits grid (17,19,23) (⟨857,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z17_19_23_rb = true := by decide +kernel
theorem z17_19_24_lll : Q.admits grid (17,19,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_llr : Q.admits grid (17,19,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_lrl : Q.admits grid (17,19,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_lrr : Q.admits grid (17,19,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rlll : Q.admits grid (17,19,24) (⟨1151,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rllr : Q.admits grid (17,19,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rlr : Q.admits grid (17,19,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrl : Q.admits grid (17,19,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrl : Q.admits grid (17,19,24) (⟨1158,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrlll : Q.admits grid (17,19,24) (⟨1222,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrllrlll : Q.admits grid (17,19,24) (⟨1286,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrllrllr : Q.admits grid (17,19,24) (⟨1286,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrllrlrl : Q.admits grid (17,19,24) (⟨1286,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrllrlrr : Q.admits grid (17,19,24) (⟨1286,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrllrr : Q.admits grid (17,19,24) (⟨1244,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrlrl : Q.admits grid (17,19,24) (⟨1223,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrlrrlll : Q.admits grid (17,19,24) (⟨1286,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrlrrllr : Q.admits grid (17,19,24) (⟨1286,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrlrrlr : Q.admits grid (17,19,24) (⟨1265,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrlrrr : Q.admits grid (17,19,24) (⟨1244,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrrll : Q.admits grid (17,19,24) (⟨1222,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrrlr : Q.admits grid (17,19,24) (⟨1222,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_19_24_rrrrrr : Q.admits grid (17,19,24) (⟨1201,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_20_20_ : Q.admits grid (17,20,20) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_20_21_ : Q.admits grid (17,20,21) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_20_22_ : Q.admits grid (17,20,22) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_20_23_l : Q.admits grid (17,20,23) (⟨855,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
def z17_20_23_rb : Bill := [⟨⟨57386,3753065,57386,3753065,57386,3753065,57386,3753065⟩,⟨1436493210560,2207126554438,24751338673,846339563728,479906431709,1281353113429,-895702106632,-50634446204⟩⟩,⟨⟨479033029,31328760131,479033029,31328760131,479033029,31328760131,479033029,31328760131⟩,⟨2250114577368,2384138777535,2240718338753,2412958742864,1034673953650,1191808183238,1052377745731,1242227746213⟩⟩]
theorem z17_20_23_r : Q.admits grid (17,20,23) (⟨856,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z17_20_23_rb = true := by decide +kernel
theorem z17_20_24_lll : Q.admits grid (17,20,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_20_24_llr : Q.admits grid (17,20,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_20_24_lr : Q.admits grid (17,20,24) (⟨1106,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rlll : Q.admits grid (17,20,24) (⟨1152,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rllr : Q.admits grid (17,20,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rlr : Q.admits grid (17,20,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rrl : Q.admits grid (17,20,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rrrl : Q.admits grid (17,20,24) (⟨1159,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rrrrlll : Q.admits grid (17,20,24) (⟨1223,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rrrrllrll : Q.admits grid (17,20,24) (⟨1265,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.left) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rrrrllrlr : Q.admits grid (17,20,24) (⟨1265,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.left) 1 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rrrrllrr : Q.admits grid (17,20,24) (⟨1244,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.left) 1 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rrrrlr : Q.admits grid (17,20,24) (⟨1202,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_20_24_rrrrr : Q.admits grid (17,20,24) (⟨1181,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z17_21_21_ : Q.admits grid (17,21,21) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_21_22_ : Q.admits grid (17,21,22) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z17_21_23_ : Q.admits grid (17,21,23) (⟨829,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
