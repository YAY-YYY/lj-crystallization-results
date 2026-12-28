import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z4_13_24_l : Q.admits grid (4,13,24) (⟨1054,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
def z4_13_24_rlllllb : Bill := [⟨⟨892778501,723188146,567868884,377971677,697832731,516058264,372923113,170841795⟩,⟨43525372645471,46137342767693,36753796602319,39678525596586,41583347928088,44382973373537,34811771884936,37924156202431⟩⟩,⟨⟨7903343536,6402040761,5027073192,3346003521,6177581330,4568418417,3301310986,1512381177⟩,⟨9217806385843,9084150405591,9637111029633,9522807937578,9018409684085,8894477297194,9419491922238,9316317345258⟩⟩]
theorem z4_13_24_rlllll : Q.admits grid (4,13,24) (⟨1165,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.left) 2 Cell.left) 0 1 z4_13_24_rlllllb = true := by decide +kernel
def z4_13_24_rllllrllb : Bill := [⟨⟨723188146,638392968,550579911,460708020,516058264,425171031,343450030,247486084⟩,⟨46137342767693,47443327828804,42907934182139,44292108961262,44382973373537,45782786096262,41153564787984,42631567228720⟩⟩,⟨⟨6402040761,5651389373,4874022141,4078429029,4568418417,3763836960,3040399797,2190876616⟩,⟨9084132030909,9010392220927,9312738265446,9243533024301,8893816737929,8824693019653,9113501264720,9049291996169⟩⟩]
theorem z4_13_24_rllllrll : Q.admits grid (4,13,24) (⟨1208,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 z4_13_24_rllllrllb = true := by decide +kernel
def z4_13_24_rllllrlrb : Bill := [⟨⟨638392968,553597790,460708020,370836130,425171031,334283798,247486084,151522138⟩,⟨47443327828804,48749312889914,44292108961262,45676283740384,45782786096262,47182598818986,42631567228720,44109569669456⟩⟩,⟨⟨5651389373,4900737986,4078429029,3282835917,3763836960,2959255504,2190876616,1341353436⟩,⟨9010441673605,8931861025292,9243541910731,9169362152351,8823699111315,8749571009488,9048249558910,8978913443317⟩⟩]
theorem z4_13_24_rllllrlr : Q.admits grid (4,13,24) (⟨1208,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 z4_13_24_rllllrlrb = true := by decide +kernel
theorem z4_13_24_rllllrr : Q.admits grid (4,13,24) (⟨1187,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rlllr : Q.admits grid (4,13,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rllrl : Q.admits grid (4,13,24) (⟨1146,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rllrrl : Q.admits grid (4,13,24) (⟨1166,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rllrrrll : Q.admits grid (4,13,24) (⟨1209,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rllrrrlrl : Q.admits grid (4,13,24) (⟨1230,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rllrrrlrr : Q.admits grid (4,13,24) (⟨1230,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rllrrrr : Q.admits grid (4,13,24) (⟨1187,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rlrll : Q.admits grid (4,13,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rlrlrll : Q.admits grid (4,13,24) (⟨1188,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rlrlrlr : Q.admits grid (4,13,24) (⟨1188,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rlrlrr : Q.admits grid (4,13,24) (⟨1168,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rlrr : Q.admits grid (4,13,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_13_24_rr : Q.admits grid (4,13,24) (⟨1088,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_14_14_ : Q.admits grid (4,14,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_15_ : Q.admits grid (4,14,15) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_16_ : Q.admits grid (4,14,16) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_17_ : Q.admits grid (4,14,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_18_ : Q.admits grid (4,14,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_19_ : Q.admits grid (4,14,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_20_ : Q.admits grid (4,14,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_21_ : Q.admits grid (4,14,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_22_ : Q.admits grid (4,14,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_23_ : Q.admits grid (4,14,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_14_24_l : Q.admits grid (4,14,24) (⟨1054,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_14_24_rll : Q.admits grid (4,14,24) (⟨1103,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_14_24_rlrlll : Q.admits grid (4,14,24) (⟨1168,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_14_24_rlrllr : Q.admits grid (4,14,24) (⟨1168,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_14_24_rlrlr : Q.admits grid (4,14,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_14_24_rlrr : Q.admits grid (4,14,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_14_24_rr : Q.admits grid (4,14,24) (⟨1088,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_15_15_ : Q.admits grid (4,15,15) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_15_16_ : Q.admits grid (4,15,16) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_15_17_ : Q.admits grid (4,15,17) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_15_18_ : Q.admits grid (4,15,18) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_15_19_ : Q.admits grid (4,15,19) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_15_20_ : Q.admits grid (4,15,20) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z4_15_21_llb : Bill := [⟨⟨199465146815,199465146815,199465146815,199465146815,98944796366,98944796366,98944796366,98944796366⟩,⟨2769400601365,1484592391818,3071771060241,1974058467747,2825583782753,1589849656612,3115705620744,2063052863291⟩⟩]
theorem z4_15_21_ll : Q.admits grid (4,15,21) (⟨870,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z4_15_21_llb = true := by decide +kernel
def z4_15_21_lrlb : Bill := [⟨⟨98944796366,98944796366,98944796366,98944796366,48684621142,48684621142,48684621142,48684621142⟩,⟨2829497818388,1588325794104,3120748739388,2063455854495,2856558685958,1639405347219,3141822315166,2106592596708⟩⟩]
theorem z4_15_21_lrl : Q.admits grid (4,15,21) (⟨898,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.right) 0 Cell.left) 0 1 z4_15_21_lrlb = true := by decide +kernel
theorem z4_15_21_lrr : Q.admits grid (4,15,21) (⟨898,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_15_21_r : Q.admits grid (4,15,21) (⟨842,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z4_15_22_llb : Bill := [⟨⟨199465146815,199465146815,199465146815,199465146815,98944796366,98944796366,98944796366,98944796366⟩,⟨1497434230803,-2309412790511,1968601118454,-1457412487955,1598486246365,-2090763054260,2054036408437,-1263876193331⟩⟩]
theorem z4_15_22_ll : Q.admits grid (4,15,22) (⟨873,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z4_15_22_llb = true := by decide +kernel
def z4_15_22_lrlb : Bill := [⟨⟨98944796366,98944796366,98944796366,98944796366,48684621142,48684621142,48684621142,48684621142⟩,⟨1597901960553,-2110955221545,2055716180644,-1279841035236,1646985919399,-2004396660184,2097165846943,-1185523348646⟩⟩]
theorem z4_15_22_lrl : Q.admits grid (4,15,22) (⟨901,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.right) 0 Cell.left) 0 1 z4_15_22_lrlb = true := by decide +kernel
def z4_15_22_lrrlb : Bill := [⟨⟨48684621142,48684621142,48684621142,48684621142,23554533529,23554533529,23554533529,23554533529⟩,⟨1646766464236,-2014304016078,2098061410478,-1193342705242,1670957250773,-1961696340820,2118477280800,-1146779171408⟩⟩]
theorem z4_15_22_lrrl : Q.admits grid (4,15,22) (⟨929,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.right) 0 Cell.right) 0 Cell.left) 0 1 z4_15_22_lrrlb = true := by decide +kernel
theorem z4_15_22_lrrr : Q.admits grid (4,15,22) (⟨929,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 0 Cell.right) 0 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_15_22_r : Q.admits grid (4,15,22) (⟨845,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_15_23_ : Q.admits grid (4,15,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_15_24_l : Q.admits grid (4,15,24) (⟨1056,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rll : Q.admits grid (4,15,24) (⟨1105,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rlrlll : Q.admits grid (4,15,24) (⟨1170,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rlrllr : Q.admits grid (4,15,24) (⟨1171,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rlrlrl : Q.admits grid (4,15,24) (⟨1170,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rlrlrrl : Q.admits grid (4,15,24) (⟨1191,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rlrlrrrl : Q.admits grid (4,15,24) (⟨1213,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rlrlrrrrl : Q.admits grid (4,15,24) (⟨1233,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rlrlrrrrr : Q.admits grid (4,15,24) (⟨1234,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rlrr : Q.admits grid (4,15,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_15_24_rr : Q.admits grid (4,15,24) (⟨1090,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_16_16_ : Q.admits grid (4,16,16) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_16_17_ : Q.admits grid (4,16,17) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_16_18_ll : Q.admits grid (4,16,18) (⟨865,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z4_16_18_lrb : Bill := [⟨⟨252448816,252448816,496296310,496296310,252448816,252448816,496296310,496296310⟩,⟨4372829439657,2993908689444,4457810425427,3127155374448,4579151627612,3272099922556,4658463931379,3396992786882⟩⟩]
theorem z4_16_18_lr : Q.admits grid (4,16,18) (⟨866,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 1 Cell.right) 0 1 z4_16_18_lrb = true := by decide +kernel
theorem z4_16_18_r : Q.admits grid (4,16,18) (⟨838,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_16_19_ll : Q.admits grid (4,16,19) (⟨867,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z4_16_19_lrb : Bill := [⟨⟨252448816,252448816,496296310,496296310,252448816,252448816,496296310,496296310⟩,⟨2993908689444,1314725092921,3127155374448,1497857194734,3272099922556,1669519019256,3396992786882,1841516351818⟩⟩]
theorem z4_16_19_lr : Q.admits grid (4,16,19) (⟨868,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 1 Cell.right) 0 1 z4_16_19_lrb = true := by decide +kernel
theorem z4_16_19_r : Q.admits grid (4,16,19) (⟨840,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_16_20_ : Q.admits grid (4,16,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
