import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z13_17_24_ll : Q.admits grid (13,17,24) (⟨1088,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_24_lrl : Q.admits grid (13,17,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_24_lrrl : Q.admits grid (13,17,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_24_lrrrl : Q.admits grid (13,17,24) (⟨1160,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_24_lrrrr : Q.admits grid (13,17,24) (⟨1161,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rll : Q.admits grid (13,17,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rlrl : Q.admits grid (13,17,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rlrr : Q.admits grid (13,17,24) (⟨1145,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rrlll : Q.admits grid (13,17,24) (⟨1167,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rrllrll : Q.admits grid (13,17,24) (⟨1209,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rrllrlrll : Q.admits grid (13,17,24) (⟨1251,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rrllrlrlr : Q.admits grid (13,17,24) (⟨1250,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rrllrlrr : Q.admits grid (13,17,24) (⟨1230,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rrllrr : Q.admits grid (13,17,24) (⟨1188,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rrlr : Q.admits grid (13,17,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_17_24_rrr : Q.admits grid (13,17,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_18_18_ : Q.admits grid (13,18,18) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_18_19_ : Q.admits grid (13,18,19) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_18_20_ : Q.admits grid (13,18,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_18_21_ : Q.admits grid (13,18,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_18_22_ : Q.admits grid (13,18,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_18_23_ : Q.admits grid (13,18,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_18_24_ll : Q.admits grid (13,18,24) (⟨1090,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_18_24_lrl : Q.admits grid (13,18,24) (⟨1116,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_18_24_lrrl : Q.admits grid (13,18,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_18_24_lrrrl : Q.admits grid (13,18,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_18_24_lrrrr : Q.admits grid (13,18,24) (⟨1163,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rl : Q.admits grid (13,18,24) (⟨1103,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrlllllll : Q.admits grid (13,18,24) (⟨1252,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrllllllr : Q.admits grid (13,18,24) (⟨1252,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrlllllr : Q.admits grid (13,18,24) (⟨1231,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrllllr : Q.admits grid (13,18,24) (⟨1210,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrlllr : Q.admits grid (13,18,24) (⟨1190,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrllr : Q.admits grid (13,18,24) (⟨1169,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrlr : Q.admits grid (13,18,24) (⟨1149,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrrl : Q.admits grid (13,18,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrrrl : Q.admits grid (13,18,24) (⟨1172,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_18_24_rrrrrl : Q.admits grid (13,18,24) (⟨1193,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z13_18_24_rrrrrrb : Bill := [⟨⟨38488422,42719688,46013425,50487434,42914895,47288950,50439898,55056696⟩,⟨83334737366581,95136478483590,81010809107614,93489600189834,83905224618667,96105230421094,81581296359699,94458352127337⟩⟩]
theorem z13_18_24_rrrrrr : Q.admits grid (13,18,24) (⟨1193,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 z13_18_24_rrrrrrb = true := by decide +kernel
theorem z13_19_19_ : Q.admits grid (13,19,19) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_19_20_ : Q.admits grid (13,19,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_19_21_ : Q.admits grid (13,19,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_19_22_ : Q.admits grid (13,19,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_19_23_ : Q.admits grid (13,19,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z13_19_24_lllllb : Bill := [⟨⟨3753065,2037582,3753065,1868805,3753065,1981323,3753065,1812546⟩,⟨5720669630139,6152664525045,3425509662115,3976254481535,5525035036858,5983790277814,3238613531682,3815760977840⟩⟩,⟨⟨31328760131,17014439736,31328760131,15606133081,31328760131,16545004185,31328760131,15136697530⟩,⟨4061221535253,4069198471223,4231761524594,4297613971259,3706283789303,3723951409825,3883366675074,3958641965086⟩⟩]
theorem z13_19_24_lllll : Q.admits grid (13,19,24) (⟨1151,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z13_19_24_lllllb = true := by decide +kernel
def z13_19_24_llllrlb : Bill := [⟨⟨2037582,1179840,1868805,926675,1981323,1095451,1812546,842286⟩,⟨6306533069608,6529089034897,3994055927855,4278451982361,6124141862897,6360856014361,3820510434966,4118924334319⟩⟩,⟨⟨17014439736,9857279539,15606133081,7744819556,16545004185,9153126211,15136697530,7040666229⟩,⟨4069283672324,4068134080713,4298301261006,4325649018589,3719646332817,3723372251235,3954999781759,3987122528025⟩⟩]
theorem z13_19_24_llllrl : Q.admits grid (13,19,24) (⟨1172,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z13_19_24_llllrlb = true := by decide +kernel
theorem z13_19_24_llllrr : Q.admits grid (13,19,24) (⟨1173,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_19_24_lllr : Q.admits grid (13,19,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_19_24_llr : Q.admits grid (13,19,24) (⟨1114,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_19_24_lrl : Q.admits grid (13,19,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_19_24_lrr : Q.admits grid (13,19,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_19_24_rll : Q.admits grid (13,19,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_19_24_rlr : Q.admits grid (13,19,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_19_24_rrll : Q.admits grid (13,19,24) (⟨1149,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_19_24_rrlrl : Q.admits grid (13,19,24) (⟨1171,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_19_24_rrlrr : Q.admits grid (13,19,24) (⟨1171,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_19_24_rrrl : Q.admits grid (13,19,24) (⟨1151,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_19_24_rrrrll : Q.admits grid (13,19,24) (⟨1194,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_19_24_rrrrlr : Q.admits grid (13,19,24) (⟨1195,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_19_24_rrrrr : Q.admits grid (13,19,24) (⟨1173,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_20_20_ : Q.admits grid (13,20,20) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_20_21_ : Q.admits grid (13,20,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_20_22_ : Q.admits grid (13,20,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_20_23_ : Q.admits grid (13,20,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z13_20_24_lllllb : Bill := [⟨⟨3753065,1869624,3753065,1754792,3753065,1812208,3753065,1697377⟩,⟨3240523062314,3675158510625,1827939150934,2332740820638,3098801172177,3554747567203,1693287375748,2219074466912⟩⟩,⟨⟨31328760131,15612966294,31328760131,14654792742,31328760131,15133879518,31328760131,14175705966⟩,⟨4231124930803,4295645233014,4210254290177,4318702674691,3886972676435,3960843175746,3872577512540,3990077947487⟩⟩]
theorem z13_20_24_lllll : Q.admits grid (13,20,24) (⟨1152,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z13_20_24_lllllb = true := by decide +kernel
def z13_20_24_llllrlb : Bill := [⟨⟨1869624,927903,1754792,755656,1812208,841779,1697377,669533⟩,⟨3993806170962,4278077911038,2202742728631,2532405552792,3820620765880,4119076588393,2038347062872,2382017403175⟩⟩,⟨⟨15612966294,7755069376,14654792742,6317809048,15133879518,7036439212,14175705966,5599178884⟩,⟨4298275658041,4325616114493,4319602480492,4368708177720,3955011695041,3987138195605,3982634419572,4036399690254⟩⟩]
theorem z13_20_24_llllrl : Q.admits grid (13,20,24) (⟨1173,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z13_20_24_llllrlb = true := by decide +kernel
theorem z13_20_24_llllrr : Q.admits grid (13,20,24) (⟨1174,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_20_24_lllr : Q.admits grid (13,20,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_20_24_llr : Q.admits grid (13,20,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_20_24_lr : Q.admits grid (13,20,24) (⟨1099,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_20_24_rll : Q.admits grid (13,20,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_20_24_rlr : Q.admits grid (13,20,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_20_24_rrl : Q.admits grid (13,20,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_20_24_rrrl : Q.admits grid (13,20,24) (⟨1152,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_20_24_rrrr : Q.admits grid (13,20,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_21_21_ : Q.admits grid (13,21,21) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
