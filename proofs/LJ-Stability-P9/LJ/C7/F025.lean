import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
def z3_6_21_llb : Bill := [⟨⟨23378750437,11574289949,23378750437,11574289949,23378750437,11574289949,23378750437,11574289949⟩,⟨54271980766183,59681922141622,48749836388561,54159777763999,43752109726441,49162051101879,38229965348819,43639906724257⟩⟩,⟨⟨1714827935,848972480,1714827935,848972480,1714827935,848972480,1714827935,848972480⟩,⟨31145202510073,31722777566501,30338263880845,31028224642563,29861465977644,30648806528909,28912364556694,29781955733267⟩⟩]
theorem z3_6_21_ll : Q.admits grid (3,6,21) (⟨866,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 z3_6_21_llb = true := by decide +kernel
theorem z3_6_21_lr : Q.admits grid (3,6,21) (⟨866,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_6_21_r : Q.admits grid (3,6,21) (⟨839,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_6_22_l : Q.admits grid (3,6,22) (⟨841,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_6_22_rlll : Q.admits grid (3,6,22) (⟨926,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_6_22_rllrll : Q.admits grid (3,6,22) (⟨1008,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 9006441587622154223652004302960140001686000904795171579403697031510769617839574885823675378019787992644469262539282281997287673950195312500000000000000000000000000000000000000000000000000000000000000000 69655531 [] = true := by decide +kernel
theorem z3_6_22_rllrlr : Q.admits grid (3,6,22) (⟨982,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_6_22_rllrr : Q.admits grid (3,6,22) (⟨954,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_6_22_rlr : Q.admits grid (3,6,22) (⟨898,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_6_22_rrllll : Q.admits grid (3,6,22) (⟨66,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 1 0 [] = true := by decide +kernel
theorem z3_6_22_rrlllr : Q.admits grid (3,6,22) (⟨1003,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 559397983124842146556946077568448383665586425299441439920225217697683416972835805009035717679884314794792500550196820628372955322265625000000000000000000000000000000000000000000000000000000000000000000 1810177 [] = true := by decide +kernel
theorem z3_6_22_rrllr : Q.admits grid (3,6,22) (⟨988,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 Cell.right) 854023534773975176628933211516553999936255813074992673500697554425772152150499320369346777724742040796764092249292700486835751342773437500000000000000000000000000000000000000000000000000000000000000000000 7624670243 [] = true := by decide +kernel
theorem z3_6_22_rrlr : Q.admits grid (3,6,22) (⟨951,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.right) 33793742239259614581600283152586254715566898670109339646239310280285596476946048867046484126748200898688301324509517120843126983642578125000000000000000000000000000000000000000000000000000000000000000000 14346289 [] = true := by decide +kernel
theorem z3_6_22_rrr : Q.admits grid (3,6,22) (⟨899,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_6_23_lll : Q.admits grid (3,6,23) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z3_6_23_llr : Q.admits grid (3,6,23) (⟨932,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.right) 80436332805924293550970932799680743484861367349984702227791436706646954513308651303353230052492159754474819787039740813332437085295096039772033691406250000000000000000000000000000000000000000000000000000 2992168193 [] = true := by decide +kernel
theorem z3_6_23_lr : Q.admits grid (3,6,23) (⟨58,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z3_6_23_r : Q.admits grid (3,6,23) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z3_6_24_ : Q.admits grid (3,6,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z3_7_7_ : Q.admits grid (3,7,7) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_8_ : Q.admits grid (3,7,8) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_9_ : Q.admits grid (3,7,9) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_10_ : Q.admits grid (3,7,10) (⟨789,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_11_ : Q.admits grid (3,7,11) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_12_ : Q.admits grid (3,7,12) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_13_ : Q.admits grid (3,7,13) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_14_ : Q.admits grid (3,7,14) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_15_ : Q.admits grid (3,7,15) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_16_ : Q.admits grid (3,7,16) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_17_ : Q.admits grid (3,7,17) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_18_ : Q.admits grid (3,7,18) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_19_ : Q.admits grid (3,7,19) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_20_ : Q.admits grid (3,7,20) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_21_ : Q.admits grid (3,7,21) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_7_22_l : Q.admits grid (3,7,22) (⟨841,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_7_22_rl : Q.admits grid (3,7,22) (⟨870,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_7_22_rrll : Q.admits grid (3,7,22) (⟨927,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_7_22_rrlrll : Q.admits grid (3,7,22) (⟨1018,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.left) 20060894701596186067156688411040583883503233086542995020775632299171241664337620980629143936900860699002758290681434728239391272051529729378000000000000000000000000000000000000000000000000000000000000000000 37884037949 [] = true := by decide +kernel
theorem z3_7_22_rrlrlr : Q.admits grid (3,7,22) (⟨983,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_7_22_rrlrr : Q.admits grid (3,7,22) (⟨955,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_7_22_rrr : Q.admits grid (3,7,22) (⟨899,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_7_23_lllll : Q.admits grid (3,7,23) (⟨64,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.left) 2 Cell.left) 1 Cell.left) 1 0 [] = true := by decide +kernel
theorem z3_7_23_llllr : Q.admits grid (3,7,23) (⟨987,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.left) 2 Cell.left) 1 Cell.right) 1608740097386571190115450325822022927561568632853955458466771037091899491971541723061849854477354474921811293505736514473796294094107582118554464721679687500000000000000000000000000000000000000000000000000 2700500147 [] = true := by decide +kernel
theorem z3_7_23_lllr : Q.admits grid (3,7,23) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z3_7_23_llr : Q.admits grid (3,7,23) (⟨929,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.right) 11171712889440246480808797746595361021369948559856537019316521361618050778848998023168333769436515720863038520594477336609498254661332543782037353515625000000000000000000000000000000000000000000000000000 424412059 [] = true := by decide +kernel
theorem z3_7_23_lr : Q.admits grid (3,7,23) (⟨58,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z3_7_23_r : Q.admits grid (3,7,23) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z3_7_24_ : Q.admits grid (3,7,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z3_8_8_ : Q.admits grid (3,8,8) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_9_ : Q.admits grid (3,8,9) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_10_ : Q.admits grid (3,8,10) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_11_ : Q.admits grid (3,8,11) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_12_ : Q.admits grid (3,8,12) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_13_ : Q.admits grid (3,8,13) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_14_ : Q.admits grid (3,8,14) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_15_ : Q.admits grid (3,8,15) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_16_ : Q.admits grid (3,8,16) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_17_ : Q.admits grid (3,8,17) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_18_ : Q.admits grid (3,8,18) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_19_ : Q.admits grid (3,8,19) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_20_ : Q.admits grid (3,8,20) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_21_ : Q.admits grid (3,8,21) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_8_22_ : Q.admits grid (3,8,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
