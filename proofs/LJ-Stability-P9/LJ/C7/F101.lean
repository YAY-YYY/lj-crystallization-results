import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z6_11_24_ll : Q.admits grid (6,11,24) (⟨1070,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_11_24_lrl : Q.admits grid (6,11,24) (⟨1096,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_11_24_lrrllllb : Bill := [⟨⟨1298960604,1406265002,1481784961,1604324722,1454970722,1575275963,1637795079,1773335683⟩,⟨63535526271268,65141425944197,58150274615348,59984184184401,60348203229955,62148671347576,54962951574036,56991429587780⟩⟩,⟨⟨2461368,1968248,1621194,1058060,1744420,1191554,904246,281365⟩,⟨30953534629500,31148446580610,29862065404791,30135196695549,30777493494596,31036146153498,29613853062294,29953612075933⟩⟩,⟨⟨1102504,881624,726171,473929,781366,533725,405033,126030⟩,⟨756004859196,499367561721,1343518833286,1081969942930,1396857195400,1134153458621,1939355994800,1673541376157⟩⟩,⟨⟨26073297810,24103357633,22716929817,20467292306,23209197122,21000581887,19852829129,17364516561⟩,⟨5987695717849,5847695628361,6546772346766,6414760840541,5856653371768,5721812709311,6375941177838,6250680743509⟩⟩]
theorem z6_11_24_lrrllll : Q.admits grid (6,11,24) (⟨1183,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 z6_11_24_lrrllllb = true := by decide +kernel
def z6_11_24_lrrlllrb : Bill := [⟨⟨1406265002,1482286944,1546584363,1633400102,1526004190,1611236839,1666323551,1762349997⟩,⟨65141425944197,66747325617125,59984184184401,61818093753453,62148671347576,63949139465197,56991429587780,59019907601525⟩⟩,⟨⟨23219995772,21471370882,19992428556,17995529264,20465805081,18505319368,17238237865,15029477751⟩,⟨5847695718960,5697802983276,6414778734784,6272224704960,5721763060873,5576396436207,6250646501579,6114269553966⟩⟩]
theorem z6_11_24_lrrlllr : Q.admits grid (6,11,24) (⟨1183,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 z6_11_24_lrrlllrb = true := by decide +kernel
theorem z6_11_24_lrrllr : Q.admits grid (6,11,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_11_24_lrrlr : Q.admits grid (6,11,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_11_24_lrrr : Q.admits grid (6,11,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_11_24_rll : Q.admits grid (6,11,24) (⟨1104,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_11_24_rlrll : Q.admits grid (6,11,24) (⟨1143,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_11_24_rlrlrllb : Bill := [⟨⟨1196445556,1129507261,663492271,581749717,969052155,895797376,436098869,348039832⟩,⟨65136539750487,66167499483075,57102155192134,58361124820846,63116627377329,64244871332263,55082242818976,56438496670034⟩⟩,⟨⟨10591563571,9998990672,5873581567,5149953612,8578557916,7930068193,3860575912,3081031134⟩,⟨6109508341632,6008536705989,7025292655803,6931691676145,5926161634651,5827695183642,6807290145889,6717647534648⟩⟩]
theorem z6_11_24_rlrlrll : Q.admits grid (6,11,24) (⟨1186,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 z6_11_24_rlrlrllb = true := by decide +kernel
def z6_11_24_rlrlrlrb : Bill := [⟨⟨1129507261,1062568965,581749717,500007164,895797376,822542597,348039832,259980795⟩,⟨66167499483075,67198459215663,58361124820846,59620094449558,64244871332263,65373115287197,56438496670034,57794750521093⟩⟩,⟨⟨9998990672,9406417773,5149953612,4426325658,7930068193,7281578471,3081031134,2301486355⟩,⟨6008421450270,5902675791348,6931690220322,6832790533279,5827392471155,5723931075447,6717451507834,6622333257676⟩⟩]
theorem z6_11_24_rlrlrlr : Q.admits grid (6,11,24) (⟨1186,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 z6_11_24_rlrlrlrb = true := by decide +kernel
theorem z6_11_24_rlrlrr : Q.admits grid (6,11,24) (⟨1166,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_11_24_rlrr : Q.admits grid (6,11,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_11_24_rr : Q.admits grid (6,11,24) (⟨1087,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_12_12_ : Q.admits grid (6,12,12) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_13_ : Q.admits grid (6,12,13) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_14_ : Q.admits grid (6,12,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_15_ : Q.admits grid (6,12,15) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_16_ : Q.admits grid (6,12,16) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_17_ : Q.admits grid (6,12,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_18_ : Q.admits grid (6,12,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_19_ : Q.admits grid (6,12,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_20_ : Q.admits grid (6,12,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_21_ : Q.admits grid (6,12,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_22_ : Q.admits grid (6,12,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_23_ : Q.admits grid (6,12,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_12_24_l : Q.admits grid (6,12,24) (⟨1054,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_12_24_rllll : Q.admits grid (6,12,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_12_24_rlllrlllb : Bill := [⟨⟨668258813,586648664,448708949,361000192,434072291,345956961,214522427,120308489⟩,⟨57028742604165,58285672994322,53564324216995,54915183180426,55113455440257,56470576308573,51649037053087,53100086494677⟩⟩,⟨⟨5915777502,5193321657,3972206956,3195763040,3842635586,3062592465,1899065040,1065033848⟩,⟨7030596495468,6937448082772,7368127314732,7279128807193,6805341426154,6715512351845,7132064467216,7046908765881⟩⟩]
theorem z6_12_24_rlllrlll : Q.admits grid (6,12,24) (⟨1208,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z6_12_24_rlllrlllb = true := by decide +kernel
def z6_12_24_rlllrllrb : Bill := [⟨⟨586648664,505038514,361000192,273291435,345956961,257841630,120308489,26094551⟩,⟨58285672994322,59542603384480,54915183180426,56266042143857,56470576308573,57827697176890,53100086494677,54551135936267⟩⟩,⟨⟨5193321657,4470865812,3195763040,2419319124,3062592465,2282549345,1065033848,231002657⟩,⟨6937445981164,6839036451560,7279169489533,7184727376134,6715278434162,6619962839137,7046714990333,6955906780658⟩⟩]
theorem z6_12_24_rlllrllr : Q.admits grid (6,12,24) (⟨1209,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 z6_12_24_rlllrllrb = true := by decide +kernel
theorem z6_12_24_rlllrlr : Q.admits grid (6,12,24) (⟨1188,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_12_24_rlllrr : Q.admits grid (6,12,24) (⟨1167,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_12_24_rllr : Q.admits grid (6,12,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_12_24_rlrl : Q.admits grid (6,12,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_12_24_rlrrll : Q.admits grid (6,12,24) (⟨1167,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_12_24_rlrrlrl : Q.admits grid (6,12,24) (⟨1189,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_12_24_rlrrlrr : Q.admits grid (6,12,24) (⟨1189,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_12_24_rlrrr : Q.admits grid (6,12,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_12_24_rr : Q.admits grid (6,12,24) (⟨1088,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_13_13_ : Q.admits grid (6,13,13) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_14_ : Q.admits grid (6,13,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_15_ : Q.admits grid (6,13,15) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_16_ : Q.admits grid (6,13,16) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_17_ : Q.admits grid (6,13,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_18_ : Q.admits grid (6,13,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_19_ : Q.admits grid (6,13,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_20_ : Q.admits grid (6,13,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_21_ : Q.admits grid (6,13,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_22_ : Q.admits grid (6,13,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_23_ : Q.admits grid (6,13,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_13_24_l : Q.admits grid (6,13,24) (⟨1054,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_13_24_rll : Q.admits grid (6,13,24) (⟨1103,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_13_24_rlrll : Q.admits grid (6,13,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_13_24_rlrlrl : Q.admits grid (6,13,24) (⟨1168,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_13_24_rlrlrr : Q.admits grid (6,13,24) (⟨1169,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_13_24_rlrr : Q.admits grid (6,13,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_13_24_rr : Q.admits grid (6,13,24) (⟨1088,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_14_14_ : Q.admits grid (6,14,14) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_15_ : Q.admits grid (6,14,15) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_16_ : Q.admits grid (6,14,16) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_17_ : Q.admits grid (6,14,17) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_18_ : Q.admits grid (6,14,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_19_ : Q.admits grid (6,14,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_20_ : Q.admits grid (6,14,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_21_ : Q.admits grid (6,14,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_22_ : Q.admits grid (6,14,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_23_ : Q.admits grid (6,14,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_14_24_l : Q.admits grid (6,14,24) (⟨1055,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_14_24_rll : Q.admits grid (6,14,24) (⟨1105,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_14_24_rlrl : Q.admits grid (6,14,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_14_24_rlrr : Q.admits grid (6,14,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_14_24_rr : Q.admits grid (6,14,24) (⟨1089,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z6_15_15_llb : Bill := [⟨⟨199977483106,199977483106,199977483106,199977483106,99587985073,99587985073,99587985073,99587985073⟩,⟨5342927853003,4940529568270,4940529568270,4602132925327,5363260827935,4961740471075,4961740471075,4623646837420⟩⟩,⟨⟨199976214125,199976214125,199976214125,199976214125,99587353126,99587353126,99587353126,99587353126⟩,⟨2626634960015,2285611381200,2285611381200,1991711483012,2634351882927,2293974712416,2293974712416,2000297916519⟩⟩,⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1588720950715,1665361819860,1665361819860,1804026497800,1549546186864,1627037853411,1627037853411,1765996176789⟩⟩]
theorem z6_15_15_ll : Q.admits grid (6,15,15) (⟨860,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.left) 0 1 z6_15_15_llb = true := by decide +kernel
theorem z6_15_15_lr : Q.admits grid (6,15,15) (⟨860,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_15_15_r : Q.admits grid (6,15,15) (⟨832,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
