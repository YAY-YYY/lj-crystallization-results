import LJ.C7.Offers
import LJ.C7.F115
import LJ.C7.F116
import LJ.C7.F117
import LJ.C7.F118
import LJ.C7.F119
import LJ.C7.F120

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
variable (g : Discount)
theorem z10_14_21_ok : Q.Covered grid (book g offers) (10,14,21) cube :=
  (Q.Covered.free z10_14_21_)
theorem z10_14_22_ok : Q.Covered grid (book g offers) (10,14,22) cube :=
  (Q.Covered.free z10_14_22_)
theorem z10_14_23_ok : Q.Covered grid (book g offers) (10,14,23) cube :=
  (Q.Covered.free z10_14_23_)
theorem z10_14_24_ok : Q.Covered grid (book g offers) (10,14,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z10_14_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_14_24_rll) (Q.Covered.free z10_14_24_rlr)) (Q.Covered.free z10_14_24_rr)))
theorem z10_15_15_ok : Q.Covered grid (book g offers) (10,15,15) cube :=
  (Q.Covered.free z10_15_15_)
theorem z10_15_16_ok : Q.Covered grid (book g offers) (10,15,16) cube :=
  (Q.Covered.free z10_15_16_)
theorem z10_15_17_ok : Q.Covered grid (book g offers) (10,15,17) cube :=
  (Q.Covered.free z10_15_17_)
theorem z10_15_18_ok : Q.Covered grid (book g offers) (10,15,18) cube :=
  (Q.Covered.free z10_15_18_)
theorem z10_15_19_ok : Q.Covered grid (book g offers) (10,15,19) cube :=
  (Q.Covered.free z10_15_19_)
theorem z10_15_20_ok : Q.Covered grid (book g offers) (10,15,20) cube :=
  (Q.Covered.free z10_15_20_)
theorem z10_15_21_ok : Q.Covered grid (book g offers) (10,15,21) cube :=
  (Q.Covered.free z10_15_21_)
theorem z10_15_22_ok : Q.Covered grid (book g offers) (10,15,22) cube :=
  (Q.Covered.free z10_15_22_)
theorem z10_15_23_ok : Q.Covered grid (book g offers) (10,15,23) cube :=
  (Q.Covered.free z10_15_23_)
theorem z10_15_24_ok : Q.Covered grid (book g offers) (10,15,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z10_15_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_15_24_rll) (Q.Covered.free z10_15_24_rlr)) (Q.Covered.free z10_15_24_rr)))
theorem z10_16_16_ok : Q.Covered grid (book g offers) (10,16,16) cube :=
  (Q.Covered.free z10_16_16_)
theorem z10_16_17_ok : Q.Covered grid (book g offers) (10,16,17) cube :=
  (Q.Covered.free z10_16_17_)
theorem z10_16_18_ok : Q.Covered grid (book g offers) (10,16,18) cube :=
  (Q.Covered.free z10_16_18_)
theorem z10_16_19_ok : Q.Covered grid (book g offers) (10,16,19) cube :=
  (Q.Covered.free z10_16_19_)
theorem z10_16_20_ok : Q.Covered grid (book g offers) (10,16,20) cube :=
  (Q.Covered.free z10_16_20_)
theorem z10_16_21_ok : Q.Covered grid (book g offers) (10,16,21) cube :=
  (Q.Covered.free z10_16_21_)
theorem z10_16_22_ok : Q.Covered grid (book g offers) (10,16,22) cube :=
  (Q.Covered.free z10_16_22_)
theorem z10_16_23_ok : Q.Covered grid (book g offers) (10,16,23) cube :=
  (Q.Covered.free z10_16_23_)
theorem z10_16_24_ok : Q.Covered grid (book g offers) (10,16,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z10_16_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_16_24_rll) (Q.Covered.free z10_16_24_rlr)) (Q.Covered.free z10_16_24_rr)))
def z10_17_17_lc : List Claim := [⟨11,⟨4380800,4592900,-5476196194200342067,2500089570033026875,134093750000000000000,119667,11169404938756,119667,11169404938756,0,⟨105586567340789,108313995693714,104518690818250,107375917817343,111155481593962,114126320801191,110074476723641,113153582137835⟩⟩⟩]
theorem z10_17_17_lh : LJ.Edge.check grid offers (10,17,17) (chop cube 1 Cell.left) z10_17_17_lb z10_17_17_lc = true := by decide +kernel
def z10_17_17_rlc : List Claim := [⟨11,⟨9185800,9610000,3844137722882782123,-1600057324821137200,85820000000000000000,123440,11505625855513,123440,11505625855513,0,⟨104518690818250,106014695652048,103422395888191,104979303715097,110074476723641,111679475525994,108972228894041,110628011449513⟩⟩⟩,⟨7,⟨8761600,9185800,-5476196194200342067,2500089570033026875,134093750000000000000,119527,11156901481030,119527,11156901481030,0,⟨107018964094145,106014695652048,108313995693714,107375917817343,112707654295574,111679475525994,114126320801191,113153582137835⟩⟩⟩]
theorem z10_17_17_rlh : LJ.Edge.check grid offers (10,17,17) (chop (chop cube 1 Cell.right) 2 Cell.left) z10_17_17_rlb z10_17_17_rlc = true := by decide +kernel
def z10_17_17_rrc : List Claim := [⟨11,⟨9185800,9610000,3844137722882782123,-1600057324821137200,85820000000000000000,117932,11014313340210,117932,11014313340210,0,⟨106014695652048,107375917817343,104979303715097,106403526281683,111679475525994,113153582137835,110628011449513,112155076228538⟩⟩⟩,⟨7,⟨9185800,9610000,3844137722882782123,-1600057324821137200,85820000000000000000,117932,11014313340210,117932,11014313340210,0,⟨106014695652048,104979303715097,107375917817343,106403526281683,111679475525994,110628011449513,113153582137835,112155076228538⟩⟩⟩]
theorem z10_17_17_rrh : LJ.Edge.check grid offers (10,17,17) (chop (chop cube 1 Cell.right) 2 Cell.right) z10_17_17_rrb z10_17_17_rrc = true := by decide +kernel
theorem z10_17_17_ok : Q.Covered grid (book g offers) (10,17,17) cube :=
  (Q.Covered.split 1 (Q.Covered.charge z10_17_17_l (funded g offers_ready z10_17_17_lc z10_17_17_lh)) (Q.Covered.split 2 (Q.Covered.charge z10_17_17_rl (funded g offers_ready z10_17_17_rlc z10_17_17_rlh)) (Q.Covered.charge z10_17_17_rr (funded g offers_ready z10_17_17_rrc z10_17_17_rrh))))
def z10_17_18_lc : List Claim := [⟨11,⟨4380800,4592900,-5476196194200342067,2500089570033026875,134093750000000000000,105353,9881238269193,105353,9881238269193,0,⟨108313995693714,111028756294264,107375917817343,110272674250827,114126320801191,117174632465576,113153582137835,116356179275860⟩⟩⟩]
theorem z10_17_18_lh : LJ.Edge.check grid offers (10,17,18) (chop cube 1 Cell.left) z10_17_18_lb z10_17_18_lc = true := by decide +kernel
def z10_17_18_rc : List Claim := [⟨11,⟨4592900,4805000,3844137722882782123,-1600057324821137200,85820000000000000000,108445,10161118547614,108445,10161118547614,0,⟨107375917817343,110272674250827,106403526281683,109471943007929,113153582137835,116356179275860,112155076228538,115503654794736⟩⟩⟩]
theorem z10_17_18_rh : LJ.Edge.check grid offers (10,17,18) (chop cube 1 Cell.right) z10_17_18_rb z10_17_18_rc = true := by decide +kernel
theorem z10_17_18_ok : Q.Covered grid (book g offers) (10,17,18) cube :=
  (Q.Covered.split 1 (Q.Covered.charge z10_17_18_l (funded g offers_ready z10_17_18_lc z10_17_18_lh)) (Q.Covered.charge z10_17_18_r (funded g offers_ready z10_17_18_rc z10_17_18_rh)))
theorem z10_17_19_ok : Q.Covered grid (book g offers) (10,17,19) cube :=
  (Q.Covered.free z10_17_19_)
theorem z10_17_20_ok : Q.Covered grid (book g offers) (10,17,20) cube :=
  (Q.Covered.free z10_17_20_)
theorem z10_17_21_ok : Q.Covered grid (book g offers) (10,17,21) cube :=
  (Q.Covered.free z10_17_21_)
theorem z10_17_22_ok : Q.Covered grid (book g offers) (10,17,22) cube :=
  (Q.Covered.free z10_17_22_)
theorem z10_17_23_ok : Q.Covered grid (book g offers) (10,17,23) cube :=
  (Q.Covered.free z10_17_23_)
theorem z10_17_24_ok : Q.Covered grid (book g offers) (10,17,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_17_24_ll) (Q.Covered.free z10_17_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_17_24_rll) (Q.Covered.split 2 (Q.Covered.free z10_17_24_rlrl) (Q.Covered.free z10_17_24_rlrr))) (Q.Covered.free z10_17_24_rr)))
theorem z10_18_18_ok : Q.Covered grid (book g offers) (10,18,18) cube :=
  (Q.Covered.free z10_18_18_)
theorem z10_18_19_ok : Q.Covered grid (book g offers) (10,18,19) cube :=
  (Q.Covered.free z10_18_19_)
theorem z10_18_20_ok : Q.Covered grid (book g offers) (10,18,20) cube :=
  (Q.Covered.free z10_18_20_)
theorem z10_18_21_ok : Q.Covered grid (book g offers) (10,18,21) cube :=
  (Q.Covered.free z10_18_21_)
theorem z10_18_22_ok : Q.Covered grid (book g offers) (10,18,22) cube :=
  (Q.Covered.free z10_18_22_)
theorem z10_18_23_ok : Q.Covered grid (book g offers) (10,18,23) cube :=
  (Q.Covered.free z10_18_23_)
theorem z10_18_24_ok : Q.Covered grid (book g offers) (10,18,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_18_24_ll) (Q.Covered.split 2 (Q.Covered.free z10_18_24_lrl) (Q.Covered.free z10_18_24_lrr))) (Q.Covered.split 2 (Q.Covered.free z10_18_24_rl) (Q.Covered.split 2 (Q.Covered.free z10_18_24_rrl) (Q.Covered.free z10_18_24_rrr))))
theorem z10_19_19_ok : Q.Covered grid (book g offers) (10,19,19) cube :=
  (Q.Covered.free z10_19_19_)
theorem z10_19_20_ok : Q.Covered grid (book g offers) (10,19,20) cube :=
  (Q.Covered.free z10_19_20_)
theorem z10_19_21_ok : Q.Covered grid (book g offers) (10,19,21) cube :=
  (Q.Covered.free z10_19_21_)
theorem z10_19_22_ok : Q.Covered grid (book g offers) (10,19,22) cube :=
  (Q.Covered.free z10_19_22_)
theorem z10_19_23_ok : Q.Covered grid (book g offers) (10,19,23) cube :=
  (Q.Covered.free z10_19_23_)
theorem z10_19_24_ok : Q.Covered grid (book g offers) (10,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_19_24_ll) (Q.Covered.split 2 (Q.Covered.free z10_19_24_lrl) (Q.Covered.free z10_19_24_lrr))) (Q.Covered.split 2 (Q.Covered.free z10_19_24_rl) (Q.Covered.split 2 (Q.Covered.free z10_19_24_rrl) (Q.Covered.free z10_19_24_rrr))))
theorem z10_20_20_ok : Q.Covered grid (book g offers) (10,20,20) cube :=
  (Q.Covered.free z10_20_20_)
theorem z10_20_21_ok : Q.Covered grid (book g offers) (10,20,21) cube :=
  (Q.Covered.free z10_20_21_)
theorem z10_20_22_ok : Q.Covered grid (book g offers) (10,20,22) cube :=
  (Q.Covered.free z10_20_22_)
theorem z10_20_23_ok : Q.Covered grid (book g offers) (10,20,23) cube :=
  (Q.Covered.free z10_20_23_)
theorem z10_20_24_ok : Q.Covered grid (book g offers) (10,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_20_24_ll) (Q.Covered.free z10_20_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_20_24_rlll) (Q.Covered.free z10_20_24_rllr)) (Q.Covered.free z10_20_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z10_20_24_rrl) (Q.Covered.free z10_20_24_rrr))))
theorem z10_21_21_ok : Q.Covered grid (book g offers) (10,21,21) cube :=
  (Q.Covered.free z10_21_21_)
theorem z10_21_22_ok : Q.Covered grid (book g offers) (10,21,22) cube :=
  (Q.Covered.free z10_21_22_)
theorem z10_21_23_ok : Q.Covered grid (book g offers) (10,21,23) cube :=
  (Q.Covered.free z10_21_23_)
def z10_21_24_llllc : List Claim := [⟨19,⟨584900211500000,627328117578750,462627910781359287,-100081754630905200,845000000000000000000000,47602,4524306629957,47602,4524306629957,0,⟨97086353314974,94259101792753,100619183364638,97788583231071,103258737155178,100201921731177,106829723259669,103767577032645⟩⟩⟩,⟨2,⟨584900211500000,627328117578750,603181307186951769041,-130484553015003690400,132031250000000000000000,175839,16004306437918,0,0,0,⟨97086353314974,94259101792753,100619183364638,97788583231071,103258737155178,100201921731177,106829723259669,103767577032645⟩⟩⟩]
theorem z10_21_24_llllh : LJ.Edge.check grid offers (10,21,24) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z10_21_24_llllb z10_21_24_llllc = true := by decide +kernel
theorem z10_21_24_ok : Q.Covered grid (book g offers) (10,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z10_21_24_llll (funded g offers_ready z10_21_24_llllc z10_21_24_llllh)) (Q.Covered.free z10_21_24_lllr)) (Q.Covered.free z10_21_24_llr)) (Q.Covered.free z10_21_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_21_24_rlll) (Q.Covered.free z10_21_24_rllr)) (Q.Covered.free z10_21_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z10_21_24_rrl) (Q.Covered.free z10_21_24_rrr))))
theorem z10_22_22_ok : Q.Covered grid (book g offers) (10,22,22) cube :=
  (Q.Covered.free z10_22_22_)
theorem z10_22_23_ok : Q.Covered grid (book g offers) (10,22,23) cube :=
  (Q.Covered.free z10_22_23_)
def z10_22_24_lllllc : List Claim := [⟨19,⟨1231711866000000,1283055021540000,462627910781359287,-100081754630905200,845000000000000000000000,47602,4524306629957,47602,4524306629957,0,⟨100619183364638,99227746292486,105826727136925,104497328662904,106829723259669,105318413701714,112165496763375,110710566972312⟩⟩⟩,⟨2,⟨1231711866000000,1283055021540000,603181307186951769041,-130484553015003690400,132031250000000000000000,175839,16004306437918,0,0,0,⟨100619183364638,99227746292486,105826727136925,104497328662904,106829723259669,105318413701714,112165496763375,110710566972312⟩⟩⟩]
theorem z10_22_24_lllllh : LJ.Edge.check grid offers (10,22,24) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z10_22_24_lllllb z10_22_24_lllllc = true := by decide +kernel
def z10_22_24_llllrlc : List Claim := [⟨19,⟨2544685605045000,2617453198620000,462627910781359287,-100081754630905200,845000000000000000000000,65437,6200657584276,65437,6200657584276,0,⟨99227746292486,98515446155467,104497328662904,103808818614397,105318413701714,104545859273171,110710566972312,109959238460369⟩⟩⟩,⟨2,⟨2544685605045000,2617453198620000,603181307186951769041,-130484553015003690400,132031250000000000000000,178485,16221928020246,0,0,0,⟨99227746292486,98515446155467,104497328662904,103808818614397,105318413701714,104545859273171,110710566972312,109959238460369⟩⟩⟩]
theorem z10_22_24_llllrlh : LJ.Edge.check grid offers (10,22,24) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) z10_22_24_llllrlb z10_22_24_llllrlc = true := by decide +kernel
theorem z10_22_24_ok : Q.Covered grid (book g offers) (10,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z10_22_24_lllll (funded g offers_ready z10_22_24_lllllc z10_22_24_lllllh)) (Q.Covered.split 2 (Q.Covered.charge z10_22_24_llllrl (funded g offers_ready z10_22_24_llllrlc z10_22_24_llllrlh)) (Q.Covered.free z10_22_24_llllrr))) (Q.Covered.free z10_22_24_lllr)) (Q.Covered.split 2 (Q.Covered.free z10_22_24_llrl) (Q.Covered.free z10_22_24_llrr))) (Q.Covered.free z10_22_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_22_24_rll) (Q.Covered.free z10_22_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z10_22_24_rrl) (Q.Covered.free z10_22_24_rrr))))
def z10_23_23_rc : List Claim := [⟨14,⟨8108125,8611250,-101509098922562151457,25063008105566828800,20437500000000000000000,0,0,133166,12365449235714,0,⟨107724419971489,111436382249642,105826727136925,110055717719187,114092350153645,118070511338723,112165496763375,116609165394114⟩⟩⟩]
theorem z10_23_23_rh : LJ.Edge.check grid offers (10,23,23) (chop cube 1 Cell.right) z10_23_23_rb z10_23_23_rc = true := by decide +kernel
theorem z10_23_23_ok : Q.Covered grid (book g offers) (10,23,23) cube :=
  (Q.Covered.split 1 (Q.Covered.free z10_23_23_l) (Q.Covered.charge z10_23_23_r (funded g offers_ready z10_23_23_rc z10_23_23_rh)))
theorem z10_23_24_ok : Q.Covered grid (book g offers) (10,23,24) cube :=
  (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_23_24_llll) (Q.Covered.split 2 (Q.Covered.free z10_23_24_lllrl) (Q.Covered.free z10_23_24_lllrr))) (Q.Covered.free z10_23_24_llr)) (Q.Covered.split 2 (Q.Covered.free z10_23_24_lrl) (Q.Covered.split 2 (Q.Covered.free z10_23_24_lrrl) (Q.Covered.free z10_23_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z10_23_24_rll) (Q.Covered.free z10_23_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z10_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z10_23_24_rrrl) (Q.Covered.free z10_23_24_rrrr)))))
theorem z11_11_11_ok : Q.Covered grid (book g offers) (11,11,11) cube :=
  (Q.Covered.free z11_11_11_)
theorem z11_11_12_ok : Q.Covered grid (book g offers) (11,11,12) cube :=
  (Q.Covered.free z11_11_12_)
theorem z11_11_13_ok : Q.Covered grid (book g offers) (11,11,13) cube :=
  (Q.Covered.free z11_11_13_)
theorem z11_11_14_ok : Q.Covered grid (book g offers) (11,11,14) cube :=
  (Q.Covered.free z11_11_14_)
theorem z11_11_15_ok : Q.Covered grid (book g offers) (11,11,15) cube :=
  (Q.Covered.free z11_11_15_)
theorem z11_11_16_ok : Q.Covered grid (book g offers) (11,11,16) cube :=
  (Q.Covered.free z11_11_16_)
theorem z11_11_17_ok : Q.Covered grid (book g offers) (11,11,17) cube :=
  (Q.Covered.free z11_11_17_)
def z11_11_18_llc : List Claim := [⟨4,⟨5953600,6330850,-7437343841744351467,4996871702327567500,239296875000000000000,62570,5932251554638,62570,5932251554638,0,⟨119708040803119,121363942875271,122785369997953,124744583697616,119070845574122,120970788799305,122097219427343,124275733103460⟩⟩⟩,⟨1,⟨5953600,6330850,-7436379050920261763,4996223495646507500,239296875000000000000,128019,11911692374016,0,0,0,⟨119708040803119,121363942875271,122785369997953,124744583697616,119070845574122,120970788799305,122097219427343,124275733103460⟩⟩⟩,⟨5,⟨5953600,6330850,-7437343841744351467,4996871702327567500,239296875000000000000,62570,5932251554638,62570,5932251554638,0,⟨119708040803119,121363942875271,119070845574122,120970788799305,122785369997953,124744583697616,122097219427343,124275733103460⟩⟩⟩,⟨1,⟨5953600,6330850,-7436379050920261763,4996223495646507500,239296875000000000000,0,0,128019,11911692374016,0,⟨119708040803119,121363942875271,119070845574122,120970788799305,122785369997953,124744583697616,122097219427343,124275733103460⟩⟩⟩]
theorem z11_11_18_llh : LJ.Edge.check grid offers (11,11,18) (chop (chop cube 0 Cell.left) 1 Cell.left) z11_11_18_llb z11_11_18_llc = true := by decide +kernel
def z11_11_18_lrc : List Claim := [⟨4,⟨5953600,6330850,-7437343841744351467,4996871702327567500,239296875000000000000,64675,6129363635557,64675,6129363635557,0,⟨122785369997953,124744583697616,125668606141561,127919252362443,122097219427343,124275733103460,124937967436966,127384786859805⟩⟩⟩,⟨1,⟨5953600,6330850,-7436379050920261763,4996223495646507500,239296875000000000000,127111,11831346554793,0,0,0,⟨122785369997953,124744583697616,125668606141561,127919252362443,122097219427343,124275733103460,124937967436966,127384786859805⟩⟩⟩,⟨5,⟨6330850,6708100,134078060265534222187,-79949947237241080000,3828750000000000000000,64588,6121221736345,64588,6121221736345,0,⟨119070845574122,120970788799305,118390501538768,120510801453421,122097219427343,124275733103460,121374005392754,123751027205378⟩⟩⟩,⟨1,⟨6330850,6708100,134060667324585347843,-79939575930344120000,3828750000000000000000,0,0,128872,11987091135339,0,⟨119070845574122,120970788799305,118390501538768,120510801453421,122097219427343,124275733103460,121374005392754,123751027205378⟩⟩⟩]
theorem z11_11_18_lrh : LJ.Edge.check grid offers (11,11,18) (chop (chop cube 0 Cell.left) 1 Cell.right) z11_11_18_lrb z11_11_18_lrc = true := by decide +kernel
def z11_11_18_rlc : List Claim := [⟨4,⟨6330850,6708100,134078060265534222187,-79949947237241080000,3828750000000000000000,64588,6121221736345,64588,6121221736345,0,⟨119070845574122,120970788799305,122097219427343,124275733103460,118390501538768,120510801453421,121374005392754,123751027205378⟩⟩⟩,⟨1,⟨6330850,6708100,134060667324585347843,-79939575930344120000,3828750000000000000000,128872,11987091135339,0,0,0,⟨119070845574122,120970788799305,122097219427343,124275733103460,118390501538768,120510801453421,121374005392754,123751027205378⟩⟩⟩,⟨5,⟨5953600,6330850,-7437343841744351467,4996871702327567500,239296875000000000000,64675,6129363635557,64675,6129363635557,0,⟨122785369997953,124744583697616,122097219427343,124275733103460,125668606141561,127919252362443,124937967436966,127384786859805⟩⟩⟩,⟨1,⟨5953600,6330850,-7436379050920261763,4996223495646507500,239296875000000000000,0,0,127111,11831346554793,0,⟨122785369997953,124744583697616,122097219427343,124275733103460,125668606141561,127919252362443,124937967436966,127384786859805⟩⟩⟩]
theorem z11_11_18_rlh : LJ.Edge.check grid offers (11,11,18) (chop (chop cube 0 Cell.right) 1 Cell.left) z11_11_18_rlb z11_11_18_rlc = true := by decide +kernel
def z11_11_18_rrc : List Claim := [⟨4,⟨6330850,6708100,134078060265534222187,-79949947237241080000,3828750000000000000000,67225,6367818206514,67225,6367818206514,0,⟨122097219427343,124275733103460,124937967436966,127384786859805,121374005392754,123751027205378,124179176163592,126804023906719⟩⟩⟩,⟨1,⟨6330850,6708100,134060667324585347843,-79939575930344120000,3828750000000000000000,127932,11903997850325,0,0,0,⟨122097219427343,124275733103460,124937967436966,127384786859805,121374005392754,123751027205378,124179176163592,126804023906719⟩⟩⟩,⟨5,⟨6330850,6708100,134078060265534222187,-79949947237241080000,3828750000000000000000,67225,6367818206514,67225,6367818206514,0,⟨122097219427343,124275733103460,121374005392754,123751027205378,124937967436966,127384786859805,124179176163592,126804023906719⟩⟩⟩,⟨1,⟨6330850,6708100,134060667324585347843,-79939575930344120000,3828750000000000000000,0,0,127932,11903997850325,0,⟨122097219427343,124275733103460,121374005392754,123751027205378,124937967436966,127384786859805,124179176163592,126804023906719⟩⟩⟩]
theorem z11_11_18_rrh : LJ.Edge.check grid offers (11,11,18) (chop (chop cube 0 Cell.right) 1 Cell.right) z11_11_18_rrb z11_11_18_rrc = true := by decide +kernel
theorem z11_11_18_ok : Q.Covered grid (book g offers) (11,11,18) cube :=
  (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.charge z11_11_18_ll (funded g offers_ready z11_11_18_llc z11_11_18_llh)) (Q.Covered.charge z11_11_18_lr (funded g offers_ready z11_11_18_lrc z11_11_18_lrh))) (Q.Covered.split 1 (Q.Covered.charge z11_11_18_rl (funded g offers_ready z11_11_18_rlc z11_11_18_rlh)) (Q.Covered.charge z11_11_18_rr (funded g offers_ready z11_11_18_rrc z11_11_18_rrh))))
def z11_11_19_llc : List Claim := [⟨6,⟨5953600,6330850,-7436379050920261763,4996223495646507500,239296875000000000000,102643,9635237572531,0,0,0,⟨121363942875271,121980880092618,124744583697616,125661542010108,120970788799305,121860007129034,124275733103460,125439764744218⟩⟩⟩,⟨7,⟨5953600,6330850,-7436379050920261763,4996223495646507500,239296875000000000000,0,0,102927,9661047794531,0,⟨121363942875271,121980880092618,120970788799305,121860007129034,124744583697616,125661542010108,124275733103460,125439764744218⟩⟩⟩]
theorem z11_11_19_llh : LJ.Edge.check grid offers (11,11,19) (chop (chop cube 0 Cell.left) 1 Cell.left) z11_11_19_llb z11_11_19_llc = true := by decide +kernel
def z11_11_19_lrc : List Claim := [⟨6,⟨5953600,6330850,-7436379050920261763,4996223495646507500,239296875000000000000,101520,9533109989493,0,0,0,⟨124744583697616,125661542010108,127919252362443,129121766576988,124275733103460,125439764744218,127384786859805,128811132321398⟩⟩⟩,⟨7,⟨6330850,6708100,134060667324585347843,-79939575930344120000,3828750000000000000000,0,0,106017,9941414244670,0,⟨120970788799305,121860007129034,120510801453421,121643671987587,124275733103460,125439764744218,123751027205378,125136684946567⟩⟩⟩]
theorem z11_11_19_lrh : LJ.Edge.check grid offers (11,11,19) (chop (chop cube 0 Cell.left) 1 Cell.right) z11_11_19_lrb z11_11_19_lrc = true := by decide +kernel
def z11_11_19_rlc : List Claim := [⟨6,⟨6330850,6708100,134060667324585347843,-79939575930344120000,3828750000000000000000,106017,9941414244670,0,0,0,⟨120970788799305,121860007129034,124275733103460,125439764744218,120510801453421,121643671987587,123751027205378,125136684946567⟩⟩⟩,⟨7,⟨5953600,6330850,-7436379050920261763,4996223495646507500,239296875000000000000,0,0,101520,9533109989493,0,⟨124744583697616,125661542010108,124275733103460,125439764744218,127919252362443,129121766576988,127384786859805,128811132321398⟩⟩⟩]
theorem z11_11_19_rlh : LJ.Edge.check grid offers (11,11,19) (chop (chop cube 0 Cell.right) 1 Cell.left) z11_11_19_rlb z11_11_19_rlc = true := by decide +kernel
def z11_11_19_rrc : List Claim := [⟨4,⟨6330850,6708100,134078060265534222187,-79949947237241080000,3828750000000000000000,67225,6367818206514,67225,6367818206514,0,⟨124275733103460,125439764744218,127384786859805,128811132321398,123751027205378,125136684946567,126804023906719,128431605071797⟩⟩⟩,⟨1,⟨6330850,6708100,134060667324585347843,-79939575930344120000,3828750000000000000000,127932,11903997850325,0,0,0,⟨124275733103460,125439764744218,127384786859805,128811132321398,123751027205378,125136684946567,126804023906719,128431605071797⟩⟩⟩,⟨5,⟨6330850,6708100,134078060265534222187,-79949947237241080000,3828750000000000000000,67225,6367818206514,67225,6367818206514,0,⟨124275733103460,125439764744218,123751027205378,125136684946567,127384786859805,128811132321398,126804023906719,128431605071797⟩⟩⟩,⟨1,⟨6330850,6708100,134060667324585347843,-79939575930344120000,3828750000000000000000,0,0,127932,11903997850325,0,⟨124275733103460,125439764744218,123751027205378,125136684946567,127384786859805,128811132321398,126804023906719,128431605071797⟩⟩⟩]
theorem z11_11_19_rrh : LJ.Edge.check grid offers (11,11,19) (chop (chop cube 0 Cell.right) 1 Cell.right) z11_11_19_rrb z11_11_19_rrc = true := by decide +kernel
theorem z11_11_19_ok : Q.Covered grid (book g offers) (11,11,19) cube :=
  (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.charge z11_11_19_ll (funded g offers_ready z11_11_19_llc z11_11_19_llh)) (Q.Covered.charge z11_11_19_lr (funded g offers_ready z11_11_19_lrc z11_11_19_lrh))) (Q.Covered.split 1 (Q.Covered.charge z11_11_19_rl (funded g offers_ready z11_11_19_rlc z11_11_19_rlh)) (Q.Covered.charge z11_11_19_rr (funded g offers_ready z11_11_19_rrc z11_11_19_rrh))))
theorem z11_11_20_ok : Q.Covered grid (book g offers) (11,11,20) cube :=
  (Q.Covered.free z11_11_20_)
theorem z11_11_21_ok : Q.Covered grid (book g offers) (11,11,21) cube :=
  (Q.Covered.free z11_11_21_)
theorem z11_11_22_ok : Q.Covered grid (book g offers) (11,11,22) cube :=
  (Q.Covered.free z11_11_22_)
theorem z11_11_23_ok : Q.Covered grid (book g offers) (11,11,23) cube :=
  (Q.Covered.free z11_11_23_)
theorem z11_11_24_ok : Q.Covered grid (book g offers) (11,11,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z11_11_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_11_24_rll) (Q.Covered.free z11_11_24_rlr)) (Q.Covered.free z11_11_24_rr)))
theorem z11_12_12_ok : Q.Covered grid (book g offers) (11,12,12) cube :=
  (Q.Covered.free z11_12_12_)
theorem z11_12_13_ok : Q.Covered grid (book g offers) (11,12,13) cube :=
  (Q.Covered.free z11_12_13_)
theorem z11_12_14_ok : Q.Covered grid (book g offers) (11,12,14) cube :=
  (Q.Covered.free z11_12_14_)
theorem z11_12_15_ok : Q.Covered grid (book g offers) (11,12,15) cube :=
  (Q.Covered.free z11_12_15_)
theorem z11_12_16_ok : Q.Covered grid (book g offers) (11,12,16) cube :=
  (Q.Covered.free z11_12_16_)
def z11_12_17_lc : List Claim := [⟨4,⟨2976800,3165425,-7437343841744351467,4996871702327567500,239296875000000000000,115578,10803414320167,115578,10803414320167,0,⟨123180538741265,125668606141561,127279971099244,130125453276408,122327604383330,124937967436966,126400075827576,129340521039916⟩⟩⟩,⟨1,⟨2976800,3165425,-7436379050920261763,4996223495646507500,239296875000000000000,125505,11689023077666,0,0,0,⟨123180538741265,125668606141561,127279971099244,130125453276408,122327604383330,124937967436966,126400075827576,129340521039916⟩⟩⟩]
theorem z11_12_17_lh : LJ.Edge.check grid offers (11,12,17) (chop cube 0 Cell.left) z11_12_17_lb z11_12_17_lc = true := by decide +kernel
def z11_12_17_rc : List Claim := [⟨4,⟨3165425,3354050,134078060265534222187,-79949947237241080000,3828750000000000000000,116381,10875417425630,116381,10875417425630,0,⟨122327604383330,124937967436966,126400075827576,129340521039916,121456467383946,124179176163592,125508380368531,128536744426022⟩⟩⟩,⟨1,⟨3165425,3354050,134060667324585347843,-79939575930344120000,3828750000000000000000,126022,11734869235033,0,0,0,⟨122327604383330,124937967436966,126400075827576,129340521039916,121456467383946,124179176163592,125508380368531,128536744426022⟩⟩⟩]
theorem z11_12_17_rh : LJ.Edge.check grid offers (11,12,17) (chop cube 0 Cell.right) z11_12_17_rb z11_12_17_rc = true := by decide +kernel
theorem z11_12_17_ok : Q.Covered grid (book g offers) (11,12,17) cube :=
  (Q.Covered.split 0 (Q.Covered.charge z11_12_17_l (funded g offers_ready z11_12_17_lc z11_12_17_lh)) (Q.Covered.charge z11_12_17_r (funded g offers_ready z11_12_17_rc z11_12_17_rh)))
def z11_12_18_lc : List Claim := [⟨4,⟨2976800,3165425,-7437343841744351467,4996871702327567500,239296875000000000000,115578,10803414320167,115578,10803414320167,0,⟨125668606141561,127919252362443,130125453276408,132845672323942,124937967436966,127384786859805,129340521039916,132220816693205⟩⟩⟩,⟨1,⟨2976800,3165425,-7436379050920261763,4996223495646507500,239296875000000000000,125505,11689023077666,0,0,0,⟨125668606141561,127919252362443,130125453276408,132845672323942,124937967436966,127384786859805,129340521039916,132220816693205⟩⟩⟩]
theorem z11_12_18_lh : LJ.Edge.check grid offers (11,12,18) (chop cube 0 Cell.left) z11_12_18_lb z11_12_18_lc = true := by decide +kernel
def z11_12_18_rc : List Claim := [⟨4,⟨3165425,3354050,134078060265534222187,-79949947237241080000,3828750000000000000000,116381,10875417425630,116381,10875417425630,0,⟨124937967436966,127384786859805,129340521039916,132220816693205,124179176163592,126804023906719,128536744426022,131563009835500⟩⟩⟩,⟨1,⟨3165425,3354050,134060667324585347843,-79939575930344120000,3828750000000000000000,126022,11734869235033,0,0,0,⟨124937967436966,127384786859805,129340521039916,132220816693205,124179176163592,126804023906719,128536744426022,131563009835500⟩⟩⟩]
theorem z11_12_18_rh : LJ.Edge.check grid offers (11,12,18) (chop cube 0 Cell.right) z11_12_18_rb z11_12_18_rc = true := by decide +kernel
theorem z11_12_18_ok : Q.Covered grid (book g offers) (11,12,18) cube :=
  (Q.Covered.split 0 (Q.Covered.charge z11_12_18_l (funded g offers_ready z11_12_18_lc z11_12_18_lh)) (Q.Covered.charge z11_12_18_r (funded g offers_ready z11_12_18_rc z11_12_18_rh)))
theorem z11_12_19_ok : Q.Covered grid (book g offers) (11,12,19) cube :=
  (Q.Covered.free z11_12_19_)
theorem z11_12_20_ok : Q.Covered grid (book g offers) (11,12,20) cube :=
  (Q.Covered.free z11_12_20_)
theorem z11_12_21_ok : Q.Covered grid (book g offers) (11,12,21) cube :=
  (Q.Covered.free z11_12_21_)
theorem z11_12_22_ok : Q.Covered grid (book g offers) (11,12,22) cube :=
  (Q.Covered.free z11_12_22_)
theorem z11_12_23_ok : Q.Covered grid (book g offers) (11,12,23) cube :=
  (Q.Covered.free z11_12_23_)
theorem z11_12_24_ok : Q.Covered grid (book g offers) (11,12,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z11_12_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_12_24_rll) (Q.Covered.free z11_12_24_rlr)) (Q.Covered.free z11_12_24_rr)))
theorem z11_13_13_ok : Q.Covered grid (book g offers) (11,13,13) cube :=
  (Q.Covered.free z11_13_13_)
theorem z11_13_14_ok : Q.Covered grid (book g offers) (11,13,14) cube :=
  (Q.Covered.free z11_13_14_)
theorem z11_13_15_ok : Q.Covered grid (book g offers) (11,13,15) cube :=
  (Q.Covered.free z11_13_15_)
theorem z11_13_16_ok : Q.Covered grid (book g offers) (11,13,16) cube :=
  (Q.Covered.free z11_13_16_)
def z11_13_17_lc : List Claim := [⟨4,⟨2976800,3165425,-7437343841744351467,4996871702327567500,239296875000000000000,115578,10803414320167,115578,10803414320167,0,⟨127279971099244,130125453276408,128901554906434,131896820588070,126400075827576,129340521039916,128015688531423,131094708296443⟩⟩⟩,⟨1,⟨2976800,3165425,-7436379050920261763,4996223495646507500,239296875000000000000,125505,11689023077666,0,0,0,⟨127279971099244,130125453276408,128901554906434,131896820588070,126400075827576,129340521039916,128015688531423,131094708296443⟩⟩⟩]
theorem z11_13_17_lh : LJ.Edge.check grid offers (11,13,17) (chop cube 0 Cell.left) z11_13_17_lb z11_13_17_lc = true := by decide +kernel
def z11_13_17_rc : List Claim := [⟨4,⟨3165425,3354050,134078060265534222187,-79949947237241080000,3828750000000000000000,116381,10875417425630,116381,10875417425630,0,⟨126400075827576,129340521039916,128015688531423,131094708296443,125508380368531,128536744426022,127120027270592,130276938652756⟩⟩⟩,⟨1,⟨3165425,3354050,134060667324585347843,-79939575930344120000,3828750000000000000000,126022,11734869235033,0,0,0,⟨126400075827576,129340521039916,128015688531423,131094708296443,125508380368531,128536744426022,127120027270592,130276938652756⟩⟩⟩]
theorem z11_13_17_rh : LJ.Edge.check grid offers (11,13,17) (chop cube 0 Cell.right) z11_13_17_rb z11_13_17_rc = true := by decide +kernel
theorem z11_13_17_ok : Q.Covered grid (book g offers) (11,13,17) cube :=
  (Q.Covered.split 0 (Q.Covered.charge z11_13_17_l (funded g offers_ready z11_13_17_lc z11_13_17_lh)) (Q.Covered.charge z11_13_17_r (funded g offers_ready z11_13_17_rc z11_13_17_rh)))
def z11_13_18_lc : List Claim := [⟨4,⟨2976800,3165425,-7437343841744351467,4996871702327567500,239296875000000000000,115578,10803414320167,115578,10803414320167,0,⟨130125453276408,132845672323942,131896820588070,134812069090065,129340521039916,132220816693205,131094708296443,134155412429157⟩⟩⟩,⟨1,⟨2976800,3165425,-7436379050920261763,4996223495646507500,239296875000000000000,125505,11689023077666,0,0,0,⟨130125453276408,132845672323942,131896820588070,134812069090065,129340521039916,132220816693205,131094708296443,134155412429157⟩⟩⟩]
theorem z11_13_18_lh : LJ.Edge.check grid offers (11,13,18) (chop cube 0 Cell.left) z11_13_18_lb z11_13_18_lc = true := by decide +kernel
def z11_13_18_rc : List Claim := [⟨4,⟨3165425,3354050,134078060265534222187,-79949947237241080000,3828750000000000000000,116381,10875417425630,116381,10875417425630,0,⟨129340521039916,132220816693205,131094708296443,134155412429157,128536744426022,131563009835500,130276938652756,133470600122952⟩⟩⟩,⟨1,⟨3165425,3354050,134060667324585347843,-79939575930344120000,3828750000000000000000,126022,11734869235033,0,0,0,⟨129340521039916,132220816693205,131094708296443,134155412429157,128536744426022,131563009835500,130276938652756,133470600122952⟩⟩⟩]
theorem z11_13_18_rh : LJ.Edge.check grid offers (11,13,18) (chop cube 0 Cell.right) z11_13_18_rb z11_13_18_rc = true := by decide +kernel
theorem z11_13_18_ok : Q.Covered grid (book g offers) (11,13,18) cube :=
  (Q.Covered.split 0 (Q.Covered.charge z11_13_18_l (funded g offers_ready z11_13_18_lc z11_13_18_lh)) (Q.Covered.charge z11_13_18_r (funded g offers_ready z11_13_18_rc z11_13_18_rh)))
theorem z11_13_19_ok : Q.Covered grid (book g offers) (11,13,19) cube :=
  (Q.Covered.free z11_13_19_)
theorem z11_13_20_ok : Q.Covered grid (book g offers) (11,13,20) cube :=
  (Q.Covered.free z11_13_20_)
theorem z11_13_21_ok : Q.Covered grid (book g offers) (11,13,21) cube :=
  (Q.Covered.free z11_13_21_)
theorem z11_13_22_ok : Q.Covered grid (book g offers) (11,13,22) cube :=
  (Q.Covered.free z11_13_22_)
theorem z11_13_23_ok : Q.Covered grid (book g offers) (11,13,23) cube :=
  (Q.Covered.free z11_13_23_)
theorem z11_13_24_ok : Q.Covered grid (book g offers) (11,13,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z11_13_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_13_24_rll) (Q.Covered.free z11_13_24_rlr)) (Q.Covered.free z11_13_24_rr)))
theorem z11_14_14_ok : Q.Covered grid (book g offers) (11,14,14) cube :=
  (Q.Covered.free z11_14_14_)
theorem z11_14_15_ok : Q.Covered grid (book g offers) (11,14,15) cube :=
  (Q.Covered.free z11_14_15_)
theorem z11_14_16_ok : Q.Covered grid (book g offers) (11,14,16) cube :=
  (Q.Covered.free z11_14_16_)
theorem z11_14_17_ok : Q.Covered grid (book g offers) (11,14,17) cube :=
  (Q.Covered.free z11_14_17_)
theorem z11_14_18_ok : Q.Covered grid (book g offers) (11,14,18) cube :=
  (Q.Covered.free z11_14_18_)
theorem z11_14_19_ok : Q.Covered grid (book g offers) (11,14,19) cube :=
  (Q.Covered.free z11_14_19_)
theorem z11_14_20_ok : Q.Covered grid (book g offers) (11,14,20) cube :=
  (Q.Covered.free z11_14_20_)
theorem z11_14_21_ok : Q.Covered grid (book g offers) (11,14,21) cube :=
  (Q.Covered.free z11_14_21_)
theorem z11_14_22_ok : Q.Covered grid (book g offers) (11,14,22) cube :=
  (Q.Covered.free z11_14_22_)
theorem z11_14_23_ok : Q.Covered grid (book g offers) (11,14,23) cube :=
  (Q.Covered.free z11_14_23_)
theorem z11_14_24_ok : Q.Covered grid (book g offers) (11,14,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z11_14_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_14_24_rll) (Q.Covered.free z11_14_24_rlr)) (Q.Covered.free z11_14_24_rr)))
theorem z11_15_15_ok : Q.Covered grid (book g offers) (11,15,15) cube :=
  (Q.Covered.free z11_15_15_)
theorem z11_15_16_ok : Q.Covered grid (book g offers) (11,15,16) cube :=
  (Q.Covered.free z11_15_16_)
theorem z11_15_17_ok : Q.Covered grid (book g offers) (11,15,17) cube :=
  (Q.Covered.free z11_15_17_)
theorem z11_15_18_ok : Q.Covered grid (book g offers) (11,15,18) cube :=
  (Q.Covered.free z11_15_18_)
theorem z11_15_19_ok : Q.Covered grid (book g offers) (11,15,19) cube :=
  (Q.Covered.free z11_15_19_)
theorem z11_15_20_ok : Q.Covered grid (book g offers) (11,15,20) cube :=
  (Q.Covered.free z11_15_20_)
theorem z11_15_21_ok : Q.Covered grid (book g offers) (11,15,21) cube :=
  (Q.Covered.free z11_15_21_)
theorem z11_15_22_ok : Q.Covered grid (book g offers) (11,15,22) cube :=
  (Q.Covered.free z11_15_22_)
theorem z11_15_23_ok : Q.Covered grid (book g offers) (11,15,23) cube :=
  (Q.Covered.free z11_15_23_)
theorem z11_15_24_ok : Q.Covered grid (book g offers) (11,15,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z11_15_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_15_24_rll) (Q.Covered.free z11_15_24_rlr)) (Q.Covered.free z11_15_24_rr)))
theorem z11_16_16_ok : Q.Covered grid (book g offers) (11,16,16) cube :=
  (Q.Covered.free z11_16_16_)
def z11_16_17_lc : List Claim := [⟨19,⟨4380800,4592900,-5476196194200342067,2500089570033026875,134093750000000000000,127221,11841084752202,127221,11841084752202,0,⟨108798136905638,107648653578164,111155481593962,110074476723641,113926136639630,112788175738222,116448784175436,115365010005259⟩⟩⟩]
theorem z11_16_17_lh : LJ.Edge.check grid offers (11,16,17) (chop cube 2 Cell.left) z11_16_17_lb z11_16_17_lc = true := by decide +kernel
def z11_16_17_rc : List Claim := [⟨19,⟨4592900,4805000,3844137722882782123,-1600057324821137200,85820000000000000000,129196,12015709799779,129196,12015709799779,0,⟨107648653578164,106479996216062,110074476723641,108972228894041,112788175738222,111635795523755,115365010005259,114265591382355⟩⟩⟩]
theorem z11_16_17_rh : LJ.Edge.check grid offers (11,16,17) (chop cube 2 Cell.right) z11_16_17_rb z11_16_17_rc = true := by decide +kernel
theorem z11_16_17_ok : Q.Covered grid (book g offers) (11,16,17) cube :=
  (Q.Covered.split 2 (Q.Covered.charge z11_16_17_l (funded g offers_ready z11_16_17_lc z11_16_17_lh)) (Q.Covered.charge z11_16_17_r (funded g offers_ready z11_16_17_rc z11_16_17_rh)))
theorem z11_16_18_ok : Q.Covered grid (book g offers) (11,16,18) cube :=
  (Q.Covered.free z11_16_18_)
theorem z11_16_19_ok : Q.Covered grid (book g offers) (11,16,19) cube :=
  (Q.Covered.free z11_16_19_)
theorem z11_16_20_ok : Q.Covered grid (book g offers) (11,16,20) cube :=
  (Q.Covered.free z11_16_20_)
theorem z11_16_21_ok : Q.Covered grid (book g offers) (11,16,21) cube :=
  (Q.Covered.free z11_16_21_)
theorem z11_16_22_ok : Q.Covered grid (book g offers) (11,16,22) cube :=
  (Q.Covered.free z11_16_22_)
theorem z11_16_23_ok : Q.Covered grid (book g offers) (11,16,23) cube :=
  (Q.Covered.free z11_16_23_)
theorem z11_16_24_ok : Q.Covered grid (book g offers) (11,16,24) cube :=
  (Q.Covered.split 2 (Q.Covered.free z11_16_24_l) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_16_24_rll) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z11_16_24_rlrlll) (Q.Covered.split 1 (Q.Covered.free z11_16_24_rlrllrl) (Q.Covered.split 0 (Q.Covered.free z11_16_24_rlrllrrl) (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z11_16_24_rlrllrrrll) (Q.Covered.free z11_16_24_rlrllrrrlr)) (Q.Covered.free z11_16_24_rlrllrrrr))))) (Q.Covered.split 2 (Q.Covered.free z11_16_24_rlrlrl) (Q.Covered.split 1 (Q.Covered.free z11_16_24_rlrlrrl) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z11_16_24_rlrlrrrlllll) (Q.Covered.split 1 (Q.Covered.free z11_16_24_rlrlrrrllllrl) (Q.Covered.free z11_16_24_rlrlrrrllllrr))) (Q.Covered.free z11_16_24_rlrlrrrlllr)) (Q.Covered.free z11_16_24_rlrlrrrllr)) (Q.Covered.free z11_16_24_rlrlrrrlr)) (Q.Covered.free z11_16_24_rlrlrrrr))))) (Q.Covered.free z11_16_24_rlrr))) (Q.Covered.free z11_16_24_rr)))
def z11_17_17_llc : List Claim := [⟨11,⟨8761600,9185800,-5476196194200342067,2500089570033026875,134093750000000000000,115492,10795699189711,115492,10795699189711,0,⟨111155481593962,112707654295574,110074476723641,111679475525994,116448784175436,118124746557941,115365010005259,117083533636200⟩⟩⟩,⟨7,⟨8761600,9185800,-5476196194200342067,2500089570033026875,134093750000000000000,115492,10795699189711,115492,10795699189711,0,⟨111155481593962,110074476723641,112707654295574,111679475525994,116448784175436,115365010005259,118124746557941,117083533636200⟩⟩⟩]
theorem z11_17_17_llh : LJ.Edge.check grid offers (11,17,17) (chop (chop cube 1 Cell.left) 2 Cell.left) z11_17_17_llb z11_17_17_llc = true := by decide +kernel
def z11_17_17_lrc : List Claim := [⟨11,⟨8761600,9185800,-5476196194200342067,2500089570033026875,134093750000000000000,110499,10346561052203,110499,10346561052203,0,⟨112707654295574,114126320801191,111679475525994,113153582137835,118124746557941,119670045028818,117083533636200,118674071443807⟩⟩⟩,⟨7,⟨9185800,9610000,3844137722882782123,-1600057324821137200,85820000000000000000,117272,10955237591842,117272,10955237591842,0,⟨110074476723641,108972228894041,111679475525994,110628011449513,115365010005259,114265591382355,117083533636200,116025284276493⟩⟩⟩]
theorem z11_17_17_lrh : LJ.Edge.check grid offers (11,17,17) (chop (chop cube 1 Cell.left) 2 Cell.right) z11_17_17_lrb z11_17_17_lrc = true := by decide +kernel
def z11_17_17_rlc : List Claim := [⟨11,⟨9185800,9610000,3844137722882782123,-1600057324821137200,85820000000000000000,117272,10955237591842,117272,10955237591842,0,⟨110074476723641,111679475525994,108972228894041,110628011449513,115365010005259,117083533636200,114265591382355,116025284276493⟩⟩⟩,⟨7,⟨8761600,9185800,-5476196194200342067,2500089570033026875,134093750000000000000,110499,10346561052203,110499,10346561052203,0,⟨112707654295574,111679475525994,114126320801191,113153582137835,118124746557941,117083533636200,119670045028818,118674071443807⟩⟩⟩]
theorem z11_17_17_rlh : LJ.Edge.check grid offers (11,17,17) (chop (chop cube 1 Cell.right) 2 Cell.left) z11_17_17_rlb z11_17_17_rlc = true := by decide +kernel
def z11_17_17_rrc : List Claim := [⟨11,⟨9185800,9610000,3844137722882782123,-1600057324821137200,85820000000000000000,112368,10514960794153,112368,10514960794153,0,⟨111679475525994,113153582137835,110628011449513,112155076228538,117083533636200,118674071443807,116025284276493,117659261294384⟩⟩⟩,⟨7,⟨9185800,9610000,3844137722882782123,-1600057324821137200,85820000000000000000,112368,10514960794153,112368,10514960794153,0,⟨111679475525994,110628011449513,113153582137835,112155076228538,117083533636200,116025284276493,118674071443807,117659261294384⟩⟩⟩]
theorem z11_17_17_rrh : LJ.Edge.check grid offers (11,17,17) (chop (chop cube 1 Cell.right) 2 Cell.right) z11_17_17_rrb z11_17_17_rrc = true := by decide +kernel
theorem z11_17_17_ok : Q.Covered grid (book g offers) (11,17,17) cube :=
  (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.charge z11_17_17_ll (funded g offers_ready z11_17_17_llc z11_17_17_llh)) (Q.Covered.charge z11_17_17_lr (funded g offers_ready z11_17_17_lrc z11_17_17_lrh))) (Q.Covered.split 2 (Q.Covered.charge z11_17_17_rl (funded g offers_ready z11_17_17_rlc z11_17_17_rlh)) (Q.Covered.charge z11_17_17_rr (funded g offers_ready z11_17_17_rrc z11_17_17_rrh))))
def z11_17_18_lc : List Claim := [⟨11,⟨4380800,4592900,-5476196194200342067,2500089570033026875,134093750000000000000,99326,9333273479083,99326,9333273479083,0,⟨114126320801191,117174632465576,113153582137835,116356179275860,119670045028818,123055124586495,118674071443807,122187340223302⟩⟩⟩]
theorem z11_17_18_lh : LJ.Edge.check grid offers (11,17,18) (chop cube 1 Cell.left) z11_17_18_lb z11_17_18_lc = true := by decide +kernel
def z11_17_18_rc : List Claim := [⟨11,⟨4592900,4805000,3844137722882782123,-1600057324821137200,85820000000000000000,100497,9439982620253,100497,9439982620253,0,⟨113153582137835,116356179275860,112155076228538,115503654794736,118674071443807,122187340223302,117659261294384,121294314278859⟩⟩⟩]
theorem z11_17_18_rh : LJ.Edge.check grid offers (11,17,18) (chop cube 1 Cell.right) z11_17_18_rb z11_17_18_rc = true := by decide +kernel
theorem z11_17_18_ok : Q.Covered grid (book g offers) (11,17,18) cube :=
  (Q.Covered.split 1 (Q.Covered.charge z11_17_18_l (funded g offers_ready z11_17_18_lc z11_17_18_lh)) (Q.Covered.charge z11_17_18_r (funded g offers_ready z11_17_18_rc z11_17_18_rh)))
theorem z11_17_19_ok : Q.Covered grid (book g offers) (11,17,19) cube :=
  (Q.Covered.free z11_17_19_)
theorem z11_17_20_ok : Q.Covered grid (book g offers) (11,17,20) cube :=
  (Q.Covered.free z11_17_20_)
theorem z11_17_21_ok : Q.Covered grid (book g offers) (11,17,21) cube :=
  (Q.Covered.free z11_17_21_)
theorem z11_17_22_ok : Q.Covered grid (book g offers) (11,17,22) cube :=
  (Q.Covered.split 1 (Q.Covered.free z11_17_22_l) (Q.Covered.free z11_17_22_r))
theorem z11_17_23_ok : Q.Covered grid (book g offers) (11,17,23) cube :=
  (Q.Covered.split 1 (Q.Covered.free z11_17_23_l) (Q.Covered.free z11_17_23_r))
theorem z11_17_24_ok : Q.Covered grid (book g offers) (11,17,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_17_24_ll) (Q.Covered.split 2 (Q.Covered.free z11_17_24_lrl) (Q.Covered.split 2 (Q.Covered.free z11_17_24_lrrl) (Q.Covered.free z11_17_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_17_24_rll) (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z11_17_24_rlrlll) (Q.Covered.free z11_17_24_rlrllr)) (Q.Covered.split 1 (Q.Covered.free z11_17_24_rlrlrl) (Q.Covered.free z11_17_24_rlrlrr))) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.free z11_17_24_rlrrllll) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z11_17_24_rlrrlllrll) (Q.Covered.free z11_17_24_rlrrlllrlr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_17_24_rlrrlllrrll) (Q.Covered.split 1 (Q.Covered.free z11_17_24_rlrrlllrrlrl) (Q.Covered.free z11_17_24_rlrrlllrrlrr))) (Q.Covered.free z11_17_24_rlrrlllrrr)))) (Q.Covered.free z11_17_24_rlrrllr)) (Q.Covered.free z11_17_24_rlrrlr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.free z11_17_24_rlrrrllll) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_17_24_rlrrrlllrll) (Q.Covered.free z11_17_24_rlrrrlllrlr)) (Q.Covered.free z11_17_24_rlrrrlllrr))) (Q.Covered.free z11_17_24_rlrrrllr)) (Q.Covered.free z11_17_24_rlrrrlr)) (Q.Covered.free z11_17_24_rlrrrr))))) (Q.Covered.free z11_17_24_rr)))
theorem z11_18_18_ok : Q.Covered grid (book g offers) (11,18,18) cube :=
  (Q.Covered.free z11_18_18_)
theorem z11_18_19_ok : Q.Covered grid (book g offers) (11,18,19) cube :=
  (Q.Covered.free z11_18_19_)
theorem z11_18_20_ok : Q.Covered grid (book g offers) (11,18,20) cube :=
  (Q.Covered.free z11_18_20_)
theorem z11_18_21_ok : Q.Covered grid (book g offers) (11,18,21) cube :=
  (Q.Covered.free z11_18_21_)
theorem z11_18_22_ok : Q.Covered grid (book g offers) (11,18,22) cube :=
  (Q.Covered.free z11_18_22_)
theorem z11_18_23_ok : Q.Covered grid (book g offers) (11,18,23) cube :=
  (Q.Covered.free z11_18_23_)
def z11_18_24_lrrlc : List Claim := [⟨21,⟨713665582268750,791776134121875,1409870893887296943358338486583672643,-181775490877112201145314256427136000,42224024074399298040000000000000000000000,208256,18597024302989,0,0,0,⟨71822370881491,68161392452303,76306341825803,72424729414552,76460829398241,72542766342472,80966482552046,76844680437824⟩⟩⟩]
theorem z11_18_24_lrrlh : LJ.Edge.check grid offers (11,18,24) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) z11_18_24_lrrlb z11_18_24_lrrlc = true := by decide +kernel
def z11_18_24_rrrrrlrc : List Claim := [⟨17,⟨7999889984112500,8583087496800000,-52135118156974013200006617156040497303,11698515721865103784918289508368612000,11451033149166443475825000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z11_18_24_rrrrrlrh : LJ.Edge.check grid offers (11,18,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) z11_18_24_rrrrrlrb z11_18_24_rrrrrlrc = true := by decide +kernel
def z11_18_24_rrrrrrrrlrrlc : List Claim := [⟨17,⟨270618554496500000,276412088889600000,452100088717786640333960594720600143,-42554136031493486024453943733340800,24464678759419435602000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z11_18_24_rrrrrrrrlrrlh : LJ.Edge.check grid offers (11,18,24) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.left) z11_18_24_rrrrrrrrlrrlb z11_18_24_rrrrrrrrlrrlc = true := by decide +kernel
def z11_18_24_rrrrrrrrlrrrc : List Claim := [⟨17,⟨272344448348000000,278165377881600000,58724477039534715145933225986838903,-6320346171545113739202205340612800,1536272608590467007000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z11_18_24_rrrrrrrrlrrrh : LJ.Edge.check grid offers (11,18,24) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.right) z11_18_24_rrrrrrrrlrrrb z11_18_24_rrrrrrrrlrrrc = true := by decide +kernel
theorem z11_18_24_ok : Q.Covered grid (book g offers) (11,18,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_18_24_lll) (Q.Covered.split 2 (Q.Covered.free z11_18_24_llrl) (Q.Covered.free z11_18_24_llrr))) (Q.Covered.split 2 (Q.Covered.free z11_18_24_lrl) (Q.Covered.split 2 (Q.Covered.charge z11_18_24_lrrl (funded g offers_ready z11_18_24_lrrlc z11_18_24_lrrlh)) (Q.Covered.free z11_18_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.free z11_18_24_rl) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 1 (Q.Covered.free z11_18_24_rrlll) (Q.Covered.free z11_18_24_rrllr)) (Q.Covered.free z11_18_24_rrlr)) (Q.Covered.split 2 (Q.Covered.free z11_18_24_rrrl) (Q.Covered.split 1 (Q.Covered.free z11_18_24_rrrrl) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z11_18_24_rrrrrll) (Q.Covered.charge z11_18_24_rrrrrlr (funded g offers_ready z11_18_24_rrrrrlrc z11_18_24_rrrrrlrh))) (Q.Covered.split 2 (Q.Covered.free z11_18_24_rrrrrrl) (Q.Covered.split 1 (Q.Covered.free z11_18_24_rrrrrrrl) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z11_18_24_rrrrrrrrll) (Q.Covered.split 1 (Q.Covered.free z11_18_24_rrrrrrrrlrl) (Q.Covered.split 0 (Q.Covered.charge z11_18_24_rrrrrrrrlrrl (funded g offers_ready z11_18_24_rrrrrrrrlrrlc z11_18_24_rrrrrrrrlrrlh)) (Q.Covered.charge z11_18_24_rrrrrrrrlrrr (funded g offers_ready z11_18_24_rrrrrrrrlrrrc z11_18_24_rrrrrrrrlrrrh))))) (Q.Covered.free z11_18_24_rrrrrrrrr))))))))))
theorem z11_19_19_ok : Q.Covered grid (book g offers) (11,19,19) cube :=
  (Q.Covered.free z11_19_19_)
theorem z11_19_20_ok : Q.Covered grid (book g offers) (11,19,20) cube :=
  (Q.Covered.free z11_19_20_)
theorem z11_19_21_ok : Q.Covered grid (book g offers) (11,19,21) cube :=
  (Q.Covered.free z11_19_21_)
theorem z11_19_22_ok : Q.Covered grid (book g offers) (11,19,22) cube :=
  (Q.Covered.free z11_19_22_)
theorem z11_19_23_ok : Q.Covered grid (book g offers) (11,19,23) cube :=
  (Q.Covered.free z11_19_23_)
def z11_19_24_lrrlc : List Claim := [⟨21,⟨773655596013750,857769854499375,4750414245516226262169631082289360252269,-744813446991261503242366437005060480000,38652855026417581919400000000000000000000000,208290,18599655745333,0,0,0,⟨76343269402350,72470275767412,80060469056953,76012581244616,80934298286147,76805017750936,84691057918147,80399089487013⟩⟩⟩]
theorem z11_19_24_lrrlh : LJ.Edge.check grid offers (11,19,24) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) z11_19_24_lrrlb z11_19_24_lrrlc = true := by decide +kernel
def z11_19_24_rrrrllrc : List Claim := [⟨17,⟨8647926028117500,9250593749760000,452122618859347428081184822891995257,-48967721407106903235305240678906000,13473808179714072971250000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z11_19_24_rrrrllrh : LJ.Edge.check grid offers (11,19,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) z11_19_24_rrrrllrb z11_19_24_rrrrllrc = true := by decide +kernel
def z11_19_24_rrrrrlrllrlc : List Claim := [⟨17,⟨143129000292420000,147062973106560000,38942250900727076569481018262662044987,-4300007011523607373576076467040752000,791564470115051558430000000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z11_19_24_rrrrrlrllrlh : LJ.Edge.check grid offers (11,19,24) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) z11_19_24_rrrrrlrllrlb z11_19_24_rrrrrlrllrlc = true := by decide +kernel
def z11_19_24_rrrrrlrllrrc : List Claim := [⟨17,⟨144060737699370000,148009499996160000,4311528042922047868353531652482510421,-483891469441125784371130681993106000,66211691563510354446250000000000000000000,1048576,0,0,0,0,⟨0,0,0,0,0,0,0,0⟩⟩⟩]
theorem z11_19_24_rrrrrlrllrrh : LJ.Edge.check grid offers (11,19,24) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) z11_19_24_rrrrrlrllrrb z11_19_24_rrrrrlrllrrc = true := by decide +kernel
theorem z11_19_24_ok : Q.Covered grid (book g offers) (11,19,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_19_24_lll) (Q.Covered.split 2 (Q.Covered.free z11_19_24_llrl) (Q.Covered.free z11_19_24_llrr))) (Q.Covered.split 2 (Q.Covered.free z11_19_24_lrl) (Q.Covered.split 2 (Q.Covered.charge z11_19_24_lrrl (funded g offers_ready z11_19_24_lrrlc z11_19_24_lrrlh)) (Q.Covered.free z11_19_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_19_24_rlll) (Q.Covered.free z11_19_24_rllr)) (Q.Covered.free z11_19_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z11_19_24_rrl) (Q.Covered.split 2 (Q.Covered.free z11_19_24_rrrl) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z11_19_24_rrrrlll) (Q.Covered.charge z11_19_24_rrrrllr (funded g offers_ready z11_19_24_rrrrllrc z11_19_24_rrrrllrh))) (Q.Covered.free z11_19_24_rrrrlr)) (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z11_19_24_rrrrrll) (Q.Covered.split 0 (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.free z11_19_24_rrrrrlrlll) (Q.Covered.split 0 (Q.Covered.charge z11_19_24_rrrrrlrllrl (funded g offers_ready z11_19_24_rrrrrlrllrlc z11_19_24_rrrrrlrllrlh)) (Q.Covered.charge z11_19_24_rrrrrlrllrr (funded g offers_ready z11_19_24_rrrrrlrllrrc z11_19_24_rrrrrlrllrrh)))) (Q.Covered.free z11_19_24_rrrrrlrlr)) (Q.Covered.free z11_19_24_rrrrrlrr))) (Q.Covered.split 2 (Q.Covered.free z11_19_24_rrrrrrl) (Q.Covered.free z11_19_24_rrrrrrr))))))))
theorem z11_20_20_ok : Q.Covered grid (book g offers) (11,20,20) cube :=
  (Q.Covered.split 1 (Q.Covered.free z11_20_20_l) (Q.Covered.free z11_20_20_r))
theorem z11_20_21_ok : Q.Covered grid (book g offers) (11,20,21) cube :=
  (Q.Covered.free z11_20_21_)
theorem z11_20_22_ok : Q.Covered grid (book g offers) (11,20,22) cube :=
  (Q.Covered.free z11_20_22_)
theorem z11_20_23_ok : Q.Covered grid (book g offers) (11,20,23) cube :=
  (Q.Covered.free z11_20_23_)
def z11_20_24_llllc : List Claim := [⟨19,⟨601206474500000,645085368232500,462627910781359287,-100081754630905200,845000000000000000000000,106077,9946849898131,106077,9946849898131,0,⟨100506770770682,97482804475425,103258737155178,100202809745298,106482674647099,103236171820516,109258043687047,105978347528567⟩⟩⟩,⟨2,⟨601206474500000,645085368232500,603181307186951769041,-130484553015003690400,132031250000000000000000,170401,15553912909969,0,0,0,⟨100506770770682,97482804475425,103258737155178,100202809745298,106482674647099,103236171820516,109258043687047,105978347528567⟩⟩⟩]
theorem z11_20_24_llllh : LJ.Edge.check grid offers (11,20,24) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z11_20_24_llllb z11_20_24_llllc = true := by decide +kernel
theorem z11_20_24_ok : Q.Covered grid (book g offers) (11,20,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z11_20_24_llll (funded g offers_ready z11_20_24_llllc z11_20_24_llllh)) (Q.Covered.free z11_20_24_lllr)) (Q.Covered.free z11_20_24_llr)) (Q.Covered.free z11_20_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_20_24_rlll) (Q.Covered.free z11_20_24_rllr)) (Q.Covered.free z11_20_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z11_20_24_rrl) (Q.Covered.split 2 (Q.Covered.free z11_20_24_rrrl) (Q.Covered.split 0 (Q.Covered.free z11_20_24_rrrrl) (Q.Covered.split 2 (Q.Covered.free z11_20_24_rrrrrl) (Q.Covered.free z11_20_24_rrrrrr)))))))
theorem z11_21_21_ok : Q.Covered grid (book g offers) (11,21,21) cube :=
  (Q.Covered.free z11_21_21_)
theorem z11_21_22_ok : Q.Covered grid (book g offers) (11,21,22) cube :=
  (Q.Covered.free z11_21_22_)
theorem z11_21_23_ok : Q.Covered grid (book g offers) (11,21,23) cube :=
  (Q.Covered.free z11_21_23_)
def z11_21_24_lllllc : List Claim := [⟨19,⟨1243994953000000,1293294645560000,462627910781359287,-100081754630905200,845000000000000000000000,72896,6896769722706,72896,6896769722706,0,⟨103258737155178,101750997896676,106829723259669,105319489054812,109258043687047,107635584675382,112883076920392,111255897079778⟩⟩⟩,⟨2,⟨1243994953000000,1293294645560000,603181307186951769041,-130484553015003690400,132031250000000000000000,167089,15277571191436,0,0,0,⟨103258737155178,101750997896676,106829723259669,105319489054812,109258043687047,107635584675382,112883076920392,111255897079778⟩⟩⟩]
theorem z11_21_24_lllllh : LJ.Edge.check grid offers (11,21,24) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z11_21_24_lllllb z11_21_24_lllllc = true := by decide +kernel
def z11_21_24_llllrlc : List Claim := [⟨19,⟨2570604163637500,2635888983680000,462627910781359287,-100081754630905200,845000000000000000000000,73325,6936704774081,73325,6936704774081,0,⟨101750997896676,100983011697777,105319489054812,104547495895095,107635584675382,106810093398720,111255897079778,110425457923686⟩⟩⟩,⟨2,⟨2570604163637500,2635888983680000,603181307186951769041,-130484553015003690400,132031250000000000000000,168694,15411676331583,0,0,0,⟨101750997896676,100983011697777,105319489054812,104547495895095,107635584675382,106810093398720,111255897079778,110425457923686⟩⟩⟩]
theorem z11_21_24_llllrlh : LJ.Edge.check grid offers (11,21,24) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) z11_21_24_llllrlb z11_21_24_llllrlc = true := by decide +kernel
def z11_21_24_llllrrlc : List Claim := [⟨19,⟨5223822584912500,5321077659920000,462627910781359287,-100081754630905200,845000000000000000000000,75121,7103766903799,75121,7103766903799,0,⟨100983011697777,100595473814410,104547495895095,104157301822786,106810093398720,106393761624202,110425457923686,110006043214685⟩⟩⟩,⟨2,⟨5223822584912500,5321077659920000,603181307186951769041,-130484553015003690400,132031250000000000000000,169655,15491801936062,0,0,0,⟨100983011697777,100595473814410,104547495895095,104157301822786,106810093398720,106393761624202,110425457923686,110006043214685⟩⟩⟩]
theorem z11_21_24_llllrrlh : LJ.Edge.check grid offers (11,21,24) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) z11_21_24_llllrrlb z11_21_24_llllrrlc = true := by decide +kernel
theorem z11_21_24_ok : Q.Covered grid (book g offers) (11,21,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z11_21_24_lllll (funded g offers_ready z11_21_24_lllllc z11_21_24_lllllh)) (Q.Covered.split 2 (Q.Covered.charge z11_21_24_llllrl (funded g offers_ready z11_21_24_llllrlc z11_21_24_llllrlh)) (Q.Covered.split 2 (Q.Covered.charge z11_21_24_llllrrl (funded g offers_ready z11_21_24_llllrrlc z11_21_24_llllrrlh)) (Q.Covered.free z11_21_24_llllrrr)))) (Q.Covered.free z11_21_24_lllr)) (Q.Covered.free z11_21_24_llr)) (Q.Covered.free z11_21_24_lr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_21_24_rlll) (Q.Covered.free z11_21_24_rllr)) (Q.Covered.free z11_21_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z11_21_24_rrl) (Q.Covered.split 2 (Q.Covered.free z11_21_24_rrrl) (Q.Covered.free z11_21_24_rrrr)))))
theorem z11_22_22_ok : Q.Covered grid (book g offers) (11,22,22) cube :=
  (Q.Covered.free z11_22_22_)
theorem z11_22_23_ok : Q.Covered grid (book g offers) (11,22,23) cube :=
  (Q.Covered.free z11_22_23_)
def z11_22_24_lllllc : List Claim := [⟨19,⟨1309833126000000,1369006713202500,462627910781359287,-100081754630905200,845000000000000000000000,55324,5251981369624,55324,5251981369624,0,⟨106829723259669,105321168676849,112165496763375,110708234448354,112883076920392,111253247897241,118365775008146,116779943452798⟩⟩⟩,⟨2,⟨1309833126000000,1369006713202500,603181307186951769041,-130484553015003690400,132031250000000000000000,166274,15209338756451,0,0,0,⟨106829723259669,105321168676849,112165496763375,110708234448354,112883076920392,111253247897241,118365775008146,116779943452798⟩⟩⟩]
theorem z11_22_24_lllllh : LJ.Edge.check grid offers (11,22,24) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) z11_22_24_lllllb z11_22_24_lllllc = true := by decide +kernel
def z11_22_24_llllrlc : List Claim := [⟨19,⟨2714674002570000,2797187013607500,462627910781359287,-100081754630905200,845000000000000000000000,67749,6416772703638,67749,6416772703638,0,⟨105321168676849,104550052145703,110708234448354,109955666070725,111253247897241,110421430171854,116779943452798,115963384966338⟩⟩⟩,⟨2,⟨2714674002570000,2797187013607500,603181307186951769041,-130484553015003690400,132031250000000000000000,168313,15379874168752,0,0,0,⟨105321168676849,104550052145703,110708234448354,109955666070725,111253247897241,110421430171854,116779943452798,115963384966338⟩⟩⟩]
theorem z11_22_24_llllrlh : LJ.Edge.check grid offers (11,22,24) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) z11_22_24_llllrlb z11_22_24_llllrlc = true := by decide +kernel
def z11_22_24_llllrrllc : List Claim := [⟨19,⟨11048711511420000,11247921641632500,462627910781359287,-100081754630905200,845000000000000000000000,75155,7106927581402,75155,7106927581402,0,⟨104550052145703,104355527471544,109955666070725,109765086165850,110421430171854,110211721908574,115963384966338,115756837288199⟩⟩⟩,⟨2,⟨11048711511420000,11247921641632500,603181307186951769041,-130484553015003690400,132031250000000000000000,169661,15492301797260,0,0,0,⟨104550052145703,104355527471544,109955666070725,109765086165850,110421430171854,110211721908574,115963384966338,115756837288199⟩⟩⟩]
theorem z11_22_24_llllrrllh : LJ.Edge.check grid offers (11,22,24) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) z11_22_24_llllrrllb z11_22_24_llllrrllc = true := by decide +kernel
def z11_22_24_llllrrlrlrlc : List Claim := [⟨19,⟨89003117331990000,89832273978150000,462627910781359287,-100081754630905200,845000000000000000000000,76890,7268116475186,76890,7268116475186,0,⟨107348515855291,107247181840635,110238684046103,110137746343597,110211721908574,110106604922420,113133371242929,113028570032485⟩⟩⟩,⟨2,⟨89003117331990000,89832273978150000,603181307186951769041,-130484553015003690400,132031250000000000000000,169990,15519703185020,0,0,0,⟨107348515855291,107247181840635,110238684046103,110137746343597,110211721908574,110106604922420,113133371242929,113028570032485⟩⟩⟩]
theorem z11_22_24_llllrrlrlrlh : LJ.Edge.check grid offers (11,22,24) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) z11_22_24_llllrrlrlrlb z11_22_24_llllrrlrlrlc = true := by decide +kernel
theorem z11_22_24_ok : Q.Covered grid (book g offers) (11,22,24) cube :=
  (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z11_22_24_lllll (funded g offers_ready z11_22_24_lllllc z11_22_24_lllllh)) (Q.Covered.split 2 (Q.Covered.charge z11_22_24_llllrl (funded g offers_ready z11_22_24_llllrlc z11_22_24_llllrlh)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.charge z11_22_24_llllrrll (funded g offers_ready z11_22_24_llllrrllc z11_22_24_llllrrllh)) (Q.Covered.split 1 (Q.Covered.split 0 (Q.Covered.free z11_22_24_llllrrlrll) (Q.Covered.split 2 (Q.Covered.charge z11_22_24_llllrrlrlrl (funded g offers_ready z11_22_24_llllrrlrlrlc z11_22_24_llllrrlrlrlh)) (Q.Covered.free z11_22_24_llllrrlrlrr))) (Q.Covered.free z11_22_24_llllrrlrr))) (Q.Covered.free z11_22_24_llllrrr)))) (Q.Covered.free z11_22_24_lllr)) (Q.Covered.split 2 (Q.Covered.free z11_22_24_llrl) (Q.Covered.free z11_22_24_llrr))) (Q.Covered.split 2 (Q.Covered.free z11_22_24_lrl) (Q.Covered.free z11_22_24_lrr))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_22_24_rlll) (Q.Covered.free z11_22_24_rllr)) (Q.Covered.free z11_22_24_rlr)) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_22_24_rrll) (Q.Covered.split 1 (Q.Covered.free z11_22_24_rrlrl) (Q.Covered.split 0 (Q.Covered.split 2 (Q.Covered.free z11_22_24_rrlrrll) (Q.Covered.free z11_22_24_rrlrrlr)) (Q.Covered.split 2 (Q.Covered.free z11_22_24_rrlrrrl) (Q.Covered.free z11_22_24_rrlrrrr))))) (Q.Covered.free z11_22_24_rrr))))
def z11_23_23_rc : List Claim := [⟨14,⟨8108125,8611250,-101509098922562151457,25063008105566828800,20437500000000000000000,0,0,133166,12365449235714,0,⟨114092350153645,118070511338723,112165496763375,116609165394114,120318718835724,124568137518462,118365775008146,123033582509992⟩⟩⟩]
theorem z11_23_23_rh : LJ.Edge.check grid offers (11,23,23) (chop cube 1 Cell.right) z11_23_23_rb z11_23_23_rc = true := by decide +kernel
theorem z11_23_23_ok : Q.Covered grid (book g offers) (11,23,23) cube :=
  (Q.Covered.split 1 (Q.Covered.free z11_23_23_l) (Q.Covered.charge z11_23_23_r (funded g offers_ready z11_23_23_rc z11_23_23_rh)))
theorem z11_23_24_ok : Q.Covered grid (book g offers) (11,23,24) cube :=
  (Q.Covered.split 1 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_23_24_llll) (Q.Covered.split 2 (Q.Covered.free z11_23_24_lllrl) (Q.Covered.free z11_23_24_lllrr))) (Q.Covered.split 2 (Q.Covered.free z11_23_24_llrl) (Q.Covered.free z11_23_24_llrr))) (Q.Covered.split 2 (Q.Covered.free z11_23_24_lrl) (Q.Covered.split 2 (Q.Covered.free z11_23_24_lrrl) (Q.Covered.free z11_23_24_lrrr)))) (Q.Covered.split 2 (Q.Covered.split 2 (Q.Covered.free z11_23_24_rll) (Q.Covered.free z11_23_24_rlr)) (Q.Covered.split 2 (Q.Covered.free z11_23_24_rrl) (Q.Covered.split 2 (Q.Covered.free z11_23_24_rrrl) (Q.Covered.free z11_23_24_rrrr)))))
theorem z12_12_12_ok : Q.Covered grid (book g offers) (12,12,12) cube :=
  (Q.Covered.free z12_12_12_)
theorem z12_12_13_ok : Q.Covered grid (book g offers) (12,12,13) cube :=
  (Q.Covered.free z12_12_13_)
theorem z12_12_14_ok : Q.Covered grid (book g offers) (12,12,14) cube :=
  (Q.Covered.free z12_12_14_)
theorem z12_12_15_ok : Q.Covered grid (book g offers) (12,12,15) cube :=
  (Q.Covered.free z12_12_15_)
theorem z12_12_16_ok : Q.Covered grid (book g offers) (12,12,16) cube :=
  (Q.Covered.free z12_12_16_)
theorem z12_12_17_ok : Q.Covered grid (book g offers) (12,12,17) cube :=
  (Q.Covered.free z12_12_17_)
theorem z12_12_18_ok : Q.Covered grid (book g offers) (12,12,18) cube :=
  (Q.Covered.free z12_12_18_)
theorem z12_12_19_ok : Q.Covered grid (book g offers) (12,12,19) cube :=
  (Q.Covered.free z12_12_19_)
theorem z12_12_20_ok : Q.Covered grid (book g offers) (12,12,20) cube :=
  (Q.Covered.free z12_12_20_)
theorem z12_12_21_ok : Q.Covered grid (book g offers) (12,12,21) cube :=
  (Q.Covered.free z12_12_21_)
theorem z12_12_22_ok : Q.Covered grid (book g offers) (12,12,22) cube :=
  (Q.Covered.split 2 (Q.Covered.free z12_12_22_l) (Q.Covered.free z12_12_22_r))
theorem z12_12_23_ok : Q.Covered grid (book g offers) (12,12,23) cube :=
  (Q.Covered.free z12_12_23_)
def keys046 : List Index := [(10,14,21),(10,14,22),(10,14,23),(10,14,24),(10,15,15),(10,15,16),(10,15,17),(10,15,18),(10,15,19),(10,15,20),(10,15,21),(10,15,22),(10,15,23),(10,15,24),(10,16,16),(10,16,17),(10,16,18),(10,16,19),(10,16,20),(10,16,21),(10,16,22),(10,16,23),(10,16,24),(10,17,17),(10,17,18),(10,17,19),(10,17,20),(10,17,21),(10,17,22),(10,17,23),(10,17,24),(10,18,18),(10,18,19),(10,18,20),(10,18,21),(10,18,22),(10,18,23),(10,18,24),(10,19,19),(10,19,20),(10,19,21),(10,19,22),(10,19,23),(10,19,24),(10,20,20),(10,20,21),(10,20,22),(10,20,23),(10,20,24),(10,21,21),(10,21,22),(10,21,23),(10,21,24),(10,22,22),(10,22,23),(10,22,24),(10,23,23),(10,23,24),(11,11,11),(11,11,12),(11,11,13),(11,11,14),(11,11,15),(11,11,16),(11,11,17),(11,11,18),(11,11,19),(11,11,20),(11,11,21),(11,11,22),(11,11,23),(11,11,24),(11,12,12),(11,12,13),(11,12,14),(11,12,15),(11,12,16),(11,12,17),(11,12,18),(11,12,19),(11,12,20),(11,12,21),(11,12,22),(11,12,23),(11,12,24),(11,13,13),(11,13,14),(11,13,15),(11,13,16),(11,13,17),(11,13,18),(11,13,19),(11,13,20),(11,13,21),(11,13,22),(11,13,23),(11,13,24),(11,14,14),(11,14,15),(11,14,16),(11,14,17),(11,14,18),(11,14,19),(11,14,20),(11,14,21),(11,14,22),(11,14,23),(11,14,24),(11,15,15),(11,15,16),(11,15,17),(11,15,18),(11,15,19),(11,15,20),(11,15,21),(11,15,22),(11,15,23),(11,15,24),(11,16,16),(11,16,17),(11,16,18),(11,16,19),(11,16,20),(11,16,21),(11,16,22),(11,16,23),(11,16,24),(11,17,17),(11,17,18),(11,17,19),(11,17,20),(11,17,21),(11,17,22),(11,17,23),(11,17,24),(11,18,18),(11,18,19),(11,18,20),(11,18,21),(11,18,22),(11,18,23),(11,18,24),(11,19,19),(11,19,20),(11,19,21),(11,19,22),(11,19,23),(11,19,24),(11,20,20),(11,20,21),(11,20,22),(11,20,23),(11,20,24),(11,21,21),(11,21,22),(11,21,23),(11,21,24),(11,22,22),(11,22,23),(11,22,24),(11,23,23),(11,23,24),(12,12,12),(12,12,13),(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23)]
theorem ok046 : ∀ r ∈ keys046, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_cons.mpr ⟨z10_14_21_ok g,
  List.forall_mem_cons.mpr ⟨z10_14_22_ok g,
  List.forall_mem_cons.mpr ⟨z10_14_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_14_24_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_15_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_16_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_17_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_18_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_19_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_20_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_21_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_22_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_15_24_ok g,
  List.forall_mem_cons.mpr ⟨z10_16_16_ok g,
  List.forall_mem_cons.mpr ⟨z10_16_17_ok g,
  List.forall_mem_cons.mpr ⟨z10_16_18_ok g,
  List.forall_mem_cons.mpr ⟨z10_16_19_ok g,
  List.forall_mem_cons.mpr ⟨z10_16_20_ok g,
  List.forall_mem_cons.mpr ⟨z10_16_21_ok g,
  List.forall_mem_cons.mpr ⟨z10_16_22_ok g,
  List.forall_mem_cons.mpr ⟨z10_16_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_16_24_ok g,
  List.forall_mem_cons.mpr ⟨z10_17_17_ok g,
  List.forall_mem_cons.mpr ⟨z10_17_18_ok g,
  List.forall_mem_cons.mpr ⟨z10_17_19_ok g,
  List.forall_mem_cons.mpr ⟨z10_17_20_ok g,
  List.forall_mem_cons.mpr ⟨z10_17_21_ok g,
  List.forall_mem_cons.mpr ⟨z10_17_22_ok g,
  List.forall_mem_cons.mpr ⟨z10_17_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_17_24_ok g,
  List.forall_mem_cons.mpr ⟨z10_18_18_ok g,
  List.forall_mem_cons.mpr ⟨z10_18_19_ok g,
  List.forall_mem_cons.mpr ⟨z10_18_20_ok g,
  List.forall_mem_cons.mpr ⟨z10_18_21_ok g,
  List.forall_mem_cons.mpr ⟨z10_18_22_ok g,
  List.forall_mem_cons.mpr ⟨z10_18_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_18_24_ok g,
  List.forall_mem_cons.mpr ⟨z10_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z10_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z10_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z10_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z10_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z10_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z10_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z10_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z10_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z10_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z10_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z10_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z10_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z10_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z10_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z10_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_11_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_12_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_13_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_14_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_15_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_16_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_17_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_18_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_19_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_11_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_12_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_13_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_14_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_15_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_16_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_17_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_18_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_19_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_12_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_13_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_14_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_15_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_16_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_17_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_18_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_19_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_13_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_14_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_15_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_16_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_17_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_18_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_19_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_14_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_15_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_16_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_17_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_18_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_19_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_15_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_16_16_ok g,
  List.forall_mem_cons.mpr ⟨z11_16_17_ok g,
  List.forall_mem_cons.mpr ⟨z11_16_18_ok g,
  List.forall_mem_cons.mpr ⟨z11_16_19_ok g,
  List.forall_mem_cons.mpr ⟨z11_16_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_16_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_16_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_16_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_16_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_17_17_ok g,
  List.forall_mem_cons.mpr ⟨z11_17_18_ok g,
  List.forall_mem_cons.mpr ⟨z11_17_19_ok g,
  List.forall_mem_cons.mpr ⟨z11_17_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_17_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_17_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_17_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_17_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_18_18_ok g,
  List.forall_mem_cons.mpr ⟨z11_18_19_ok g,
  List.forall_mem_cons.mpr ⟨z11_18_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_18_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_18_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_18_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_18_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_19_19_ok g,
  List.forall_mem_cons.mpr ⟨z11_19_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_19_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_19_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_19_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_19_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_20_20_ok g,
  List.forall_mem_cons.mpr ⟨z11_20_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_20_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_20_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_20_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_21_21_ok g,
  List.forall_mem_cons.mpr ⟨z11_21_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_21_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_21_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_22_22_ok g,
  List.forall_mem_cons.mpr ⟨z11_22_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_22_24_ok g,
  List.forall_mem_cons.mpr ⟨z11_23_23_ok g,
  List.forall_mem_cons.mpr ⟨z11_23_24_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_12_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_13_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_14_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_15_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_16_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_17_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_18_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_19_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_20_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_21_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_22_ok g,
  List.forall_mem_cons.mpr ⟨z12_12_23_ok g,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LJ.C7
