import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z2_3_9_ : Q.admits grid (2,3,9) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_10_ : Q.admits grid (2,3,10) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_11_ : Q.admits grid (2,3,11) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_12_ : Q.admits grid (2,3,12) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_13_ : Q.admits grid (2,3,13) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_14_ : Q.admits grid (2,3,14) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_15_ : Q.admits grid (2,3,15) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_16_ : Q.admits grid (2,3,16) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_17_ : Q.admits grid (2,3,17) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_18_ll : Q.admits grid (2,3,18) (⟨860,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z2_3_18_lrlb : Bill := [⟨⟨101378116697,152067175046,101378116697,152067175046,101378116697,152067175046,101378116697,152067175046⟩,⟨29073711173874,29410967809981,27571520140802,27978066032695,27448869114447,27868400228849,25775829950231,26248465605161⟩⟩,⟨⟨38038543,57057814,38038543,57057814,38038543,57057814,38038543,57057814⟩,⟨6749143714217,6225175794002,8254395205938,7824448215005,8771014250632,8358687346294,10044436148083,9704168586755⟩⟩,⟨⟨18205294790,27307942186,18205294790,27307942186,18205294790,27307942186,18205294790,27307942186⟩,⟨12905483608019,12722011572502,12824544213448,12712434196209,12878616840185,12779880493587,12621718455742,12577675252385⟩⟩]
theorem z2_3_18_lrl : Q.admits grid (2,3,18) (⟨889,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z2_3_18_lrlb = true := by decide +kernel
def z2_3_18_lrrb : Bill := [⟨⟨152067175046,197416410052,152067175046,197416410052,152067175046,197416410052,152067175046,197416410052⟩,⟨29506711957155,29833549742943,28027150712606,28428689227133,27909280993466,28324853649288,26241799773794,26713959875349⟩⟩,⟨⟨57057814,74073507,57057814,74073507,57057814,74073507,57057814,74073507⟩,⟨6237329734826,5684449432114,7830720073295,7378183027290,8362611013775,7928925610404,9703574065087,9345900886622⟩⟩,⟨⟨27307942186,35451673976,27307942186,35451673976,27307942186,35451673976,27307942186,35451673976⟩,⟨12732417054631,12525677565718,12718637507358,12588735342879,12784302520425,12668835902775,12577228097184,12519967443520⟩⟩]
theorem z2_3_18_lrr : Q.admits grid (2,3,18) (⟨889,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 z2_3_18_lrrb = true := by decide +kernel
def z2_3_18_rb : Bill := [⟨⟨197416410052,0,197416410052,0,197416410052,0,197416410052,0⟩,⟨29848191037794,30889143821091,28436603283562,29842921832321,28331579638037,29806479504664,26713824564421,28455304046596⟩⟩,⟨⟨74073507,0,74073507,0,74073507,0,74073507,0⟩,⟨5686951713477,3110018939915,7379511990493,5292563744467,7929808356217,5934833107691,9345881873579,7708411074900⟩⟩,⟨⟨35451673976,0,35451673976,0,35451673976,0,35451673976,0⟩,⟨12526963927070,11418742467649,12589555445260,11857064529281,12669385119703,12007421051799,12519960717753,12132138655720⟩⟩]
theorem z2_3_18_r : Q.admits grid (2,3,18) (⟨834,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z2_3_18_rb = true := by decide +kernel
theorem z2_3_19_ : Q.admits grid (2,3,19) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_20_ : Q.admits grid (2,3,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_21_ : Q.admits grid (2,3,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_3_22_ll : Q.admits grid (2,3,22) (⟨907,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 0 Cell.left) 11933796737796422146427221590103694491079737874883837033274165768499486836656600431275656200484661704253055251075460217596582266411157623563529678344726562500000000000000000000000000000000000000000000000000 122715787591 [] = true := by decide +kernel
theorem z2_3_22_lrl : Q.admits grid (2,3,22) (⟨898,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_3_22_lrr : Q.admits grid (2,3,22) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_3_22_r : Q.admits grid (2,3,22) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_3_23_ : Q.admits grid (2,3,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_3_24_ : Q.admits grid (2,3,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_4_4_ : Q.admits grid (2,4,4) (⟨780,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_5_ : Q.admits grid (2,4,5) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_6_ : Q.admits grid (2,4,6) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_7_ : Q.admits grid (2,4,7) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_8_ : Q.admits grid (2,4,8) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_9_ : Q.admits grid (2,4,9) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_10_ : Q.admits grid (2,4,10) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_11_ : Q.admits grid (2,4,11) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_12_ : Q.admits grid (2,4,12) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_13_ : Q.admits grid (2,4,13) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_14_ : Q.admits grid (2,4,14) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_15_ : Q.admits grid (2,4,15) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_16_ : Q.admits grid (2,4,16) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_17_ : Q.admits grid (2,4,17) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_18_ll : Q.admits grid (2,4,18) (⟨859,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z2_4_18_lrlb : Bill := [⟨⟨101378116697,152067175046,101378116697,152067175046,101378116697,152067175046,101378116697,152067175046⟩,⟨27571520140802,27978066032695,25913079103048,26371748052665,25775829950231,26248465605161,23995034442024,24508893410636⟩⟩,⟨⟨38038543,57057814,38038543,57057814,38038543,57057814,38038543,57057814⟩,⟨8254395205938,7824448215005,9335123148406,8975903693344,10044436148083,9704168586755,10959137180848,10674806924899⟩⟩,⟨⟨18205294790,27307942186,18205294790,27307942186,18205294790,27307942186,18205294790,27307942186⟩,⟨12824544213448,12712434196209,12494756831719,12436329114220,12621718455742,12577675252385,12165916414776,12164329705301⟩⟩]
theorem z2_4_18_lrl : Q.admits grid (2,4,18) (⟨887,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z2_4_18_lrlb = true := by decide +kernel
def z2_4_18_lrrb : Bill := [⟨⟨152067175046,197416410052,152067175046,197416410052,152067175046,197416410052,152067175046,197416410052⟩,⟨28027150712606,28428689227133,26375741208673,26832866714065,26241799773794,26713959875349,24456504007875,24972242233388⟩⟩,⟨⟨57057814,74073507,57057814,74073507,57057814,74073507,57057814,74073507⟩,⟨7830720073295,7378183027290,8978537407976,8600668705749,9703574065087,9345900886622,10671545984834,10372409998080⟩⟩,⟨⟨27307942186,35451673976,27307942186,35451673976,27307942186,35451673976,27307942186,35451673976⟩,⟨12718637507358,12588735342879,12437657356218,12364932085773,12577228097184,12519967443520,12158532259422,12146096154397⟩⟩]
theorem z2_4_18_lrr : Q.admits grid (2,4,18) (⟨888,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 z2_4_18_lrrb = true := by decide +kernel
def z2_4_18_rb : Bill := [⟨⟨197416410052,0,197416410052,0,197416410052,0,197416410052,0⟩,⟨28436603283562,29842921832321,26834277876537,28503458891264,26713824564421,28455304046596,24965509097792,26907495651263⟩⟩,⟨⟨74073507,0,74073507,0,74073507,0,74073507,0⟩,⟨7379511990493,5292563744467,8601257446089,6866828656918,9345881873579,7708411074900,10371843057242,9003268175706⟩⟩,⟨⟨35451673976,0,35451673976,0,35451673976,0,35451673976,0⟩,⟨12589555445260,11857064529281,12365194094937,11903022586316,12519960717753,12132138655720,12145467829073,11963840867904⟩⟩]
theorem z2_4_18_r : Q.admits grid (2,4,18) (⟨833,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z2_4_18_rb = true := by decide +kernel
theorem z2_4_19_ : Q.admits grid (2,4,19) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_20_ : Q.admits grid (2,4,20) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_21_ : Q.admits grid (2,4,21) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_4_22_llll : Q.admits grid (2,4,22) (⟨924,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 2 Cell.left) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_4_22_lllr : Q.admits grid (2,4,22) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 2 Cell.left) 0 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_4_22_llrl : Q.admits grid (2,4,22) (⟨924,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_4_22_llrr : Q.admits grid (2,4,22) (⟨963,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.left) 2 Cell.left) 0 Cell.right) 2 Cell.right) 23867593475591905482272319770314815145039937665982047030311366879375023388355600948235785702844710783109589846957954999539026503629074352256000000000000000000000000000000000000000000000000000000000000000000 253827596039 [] = true := by decide +kernel
theorem z2_4_22_lr : Q.admits grid (2,4,22) (⟨58,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_4_22_rllll : Q.admits grid (2,4,22) (⟨952,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 0 Cell.right) 0 Cell.left) 0 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_4_22_rlllr : Q.admits grid (2,4,22) (⟨992,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 0 Cell.right) 0 Cell.left) 0 Cell.left) 2 Cell.left) 2 Cell.right) 31410076185445985554073772612615117027121319617466992972975798241408471203488549623145934730065757389919568201952415682256207676425302478272000000000000000000000000000000000000000000000000000000000000000000 309842146501 [] = true := by decide +kernel
theorem z2_4_22_rllr : Q.admits grid (2,4,22) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.right) 0 Cell.left) 0 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_4_22_rlrll : Q.admits grid (2,4,22) (⟨953,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 0 Cell.right) 0 Cell.left) 0 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_4_22_rlrlr : Q.admits grid (2,4,22) (⟨988,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 0 Cell.right) 0 Cell.left) 0 Cell.right) 2 Cell.left) 2 Cell.right) 1852932699154702889083323703517221869283740219396795413705606680212989370108625390162026502178929519894803399975421758664603793983408725561600000000000000000000000000000000000000000000000000000000000000000 16874849897 [] = true := by decide +kernel
theorem z2_4_22_rlrr : Q.admits grid (2,4,22) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.right) 0 Cell.left) 0 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_4_22_rrll : Q.admits grid (2,4,22) (⟨925,29⟩ : Cfg) (chop (chop (chop (chop cube 0 Cell.right) 0 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_4_22_rrlrl : Q.admits grid (2,4,22) (⟨987,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 0 Cell.right) 0 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 34129246542516645806892810110313046178995577183709919497259217412837198095757165808799946402441662014096760559805041542236432402289994744000000000000000000000000000000000000000000000000000000000000000000 17293564531 [] = true := by decide +kernel
theorem z2_4_22_rrlrr : Q.admits grid (2,4,22) (⟨985,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 0 Cell.right) 0 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 294562992338813533151809348704382635431674300420303638779103991272114930153691913521406498836522738129572505560508529459687538461976773808000000000000000000000000000000000000000000000000000000000000000000 2154405787 [] = true := by decide +kernel
theorem z2_4_22_rrr : Q.admits grid (2,4,22) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 0 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_4_23_ : Q.admits grid (2,4,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_4_24_ : Q.admits grid (2,4,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_5_5_ : Q.admits grid (2,5,5) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_6_ : Q.admits grid (2,5,6) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_7_ : Q.admits grid (2,5,7) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_8_ : Q.admits grid (2,5,8) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_9_ : Q.admits grid (2,5,9) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_10_ : Q.admits grid (2,5,10) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_11_ : Q.admits grid (2,5,11) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_12_ : Q.admits grid (2,5,12) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_13_ : Q.admits grid (2,5,13) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_14_ : Q.admits grid (2,5,14) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_15_ : Q.admits grid (2,5,15) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_16_ : Q.admits grid (2,5,16) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_17_ : Q.admits grid (2,5,17) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_18_ : Q.admits grid (2,5,18) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_19_ : Q.admits grid (2,5,19) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
