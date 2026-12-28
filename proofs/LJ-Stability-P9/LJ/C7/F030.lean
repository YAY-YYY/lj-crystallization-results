import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z3_21_24_llll : Q.admits grid (3,21,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_21_24_lllrb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨1288024026878,-503817817141,1420122899305,62344359264,1405114797465,-333120670253,1474105614786,173400916946⟩⟩,⟨⟨39038338358,12888571995,39038338358,9463320827,39038338358,12081191362,39038338358,8655940194⟩,⟨4976029594170,6124091893565,3559083034654,5043788547745,4720925382669,5917293878011,3301113564504,4835027346189⟩⟩,⟨⟨49901690,6963503,49901690,1339205,49901690,5637776,49901690,13478⟩,⟨5214126429774,5070713074184,4855836007274,5022702034289,5371714556947,5246591662542,5008362185303,5195112332722⟩⟩]
theorem z3_21_24_lllr : Q.admits grid (3,21,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.right) 0 1 z3_21_24_lllrb = true := by decide +kernel
theorem z3_21_24_llr : Q.admits grid (3,21,24) (⟨1105,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_21_24_lrl : Q.admits grid (3,21,24) (⟨1109,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_21_24_lrr : Q.admits grid (3,21,24) (⟨1112,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_21_24_rll : Q.admits grid (3,21,24) (⟨1114,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_21_24_rlr : Q.admits grid (3,21,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_21_24_rrl : Q.admits grid (3,21,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_21_24_rrrl : Q.admits grid (3,21,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_21_24_rrrrll : Q.admits grid (3,21,24) (⟨1184,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_21_24_rrrrlr : Q.admits grid (3,21,24) (⟨1185,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_21_24_rrrrrl : Q.admits grid (3,21,24) (⟨1185,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_21_24_rrrrrr : Q.admits grid (3,21,24) (⟨1185,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_22_22_l : Q.admits grid (3,22,22) (⟨852,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_22_22_rllb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨1015934818297,437129495256,437129495256,291304796067,947166084534,378197569868,378197569868,226658166643⟩⟩]
theorem z3_22_22_rll : Q.admits grid (3,22,22) (⟨906,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 z3_22_22_rllb = true := by decide +kernel
def z3_22_22_rlrb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨1165378626854,1568658852002,-21164619005,657985552437,1127631020422,1546891412237,-62582829768,622597919525⟩⟩]
theorem z3_22_22_rlr : Q.admits grid (3,22,22) (⟨908,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 z3_22_22_rlrb = true := by decide +kernel
def z3_22_22_rrlb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨1165378626854,-21164619005,1568658852002,657985552437,1127631020422,-62582829768,1546891412237,622597919525⟩⟩]
theorem z3_22_22_rrl : Q.admits grid (3,22,22) (⟨908,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 z3_22_22_rrlb = true := by decide +kernel
theorem z3_22_22_rrr : Q.admits grid (3,22,22) (⟨909,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_22_23_l : Q.admits grid (3,22,23) (⟨854,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_22_23_rb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨1557127226116,1393105292267,-536555349979,493431107285,1535789832833,1440294938890,-574801975847,479805925818⟩⟩]
theorem z3_22_23_r : Q.admits grid (3,22,23) (⟨854,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_22_23_rb = true := by decide +kernel
theorem z3_22_24_llll : Q.admits grid (3,22,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_22_24_lllrb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨1420118980294,61569938643,379434746594,27105419799,1474105624675,170943201516,363960786477,65030974744⟩⟩,⟨⟨35228603537,10587169447,35228603537,5525773165,35228603537,9891227458,35228603537,4829831176⟩,⟨3556967553421,5029553027409,572929350009,2712578045354,3301394993494,4824110799359,320145923113,2510180579592⟩⟩,⟨⟨33204760,6293270,33204760,765600,33204760,5533215,33204760,5545⟩,⟨4855981150997,5022028582401,3416252295083,4263723303459,5008387834213,5194288140471,3573610969535,4441388712019⟩⟩]
theorem z3_22_24_lllr : Q.admits grid (3,22,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.right) 0 1 z3_22_24_lllrb = true := by decide +kernel
theorem z3_22_24_llr : Q.admits grid (3,22,24) (⟨1109,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_22_24_lrl : Q.admits grid (3,22,24) (⟨1112,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_22_24_lrr : Q.admits grid (3,22,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_22_24_rl : Q.admits grid (3,22,24) (⟨1098,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_22_24_rrl : Q.admits grid (3,22,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_22_24_rrrll : Q.admits grid (3,22,24) (⟨1166,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z3_22_24_rrrlrlb : Bill := [⟨⟨101109275,182164940,165357512,250696393,171782336,257549538,236030573,326080991⟩,⟨41473503054464,48699696236237,41342285604530,48950331737508,40410167021542,48056398449641,40278949571607,48307033950912⟩⟩]
theorem z3_22_24_rrrlrl : Q.admits grid (3,22,24) (⟨1187,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 z3_22_24_rrrlrlb = true := by decide +kernel
def z3_22_24_rrrlrrlb : Bill := [⟨⟨158138320,208290880,233654042,286323792,241205614,294127084,316721335,372159996⟩,⟨41342285604530,45146308671019,41211068154595,45206017696687,40278949571607,44292991761260,40147732121673,44352700786928⟩⟩]
theorem z3_22_24_rrrlrrl : Q.admits grid (3,22,24) (⟨1209,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 z3_22_24_rrrlrrlb = true := by decide +kernel
def z3_22_24_rrrlrrrb : Bill := [⟨⟨208614315,260935380,290021227,344968322,298161919,353371616,379568831,437404558⟩,⟨45146308671019,48950331737508,45206017696687,49200967238779,44292991761260,48307033950912,44352700786928,48557669452183⟩⟩]
theorem z3_22_24_rrrlrrr : Q.admits grid (3,22,24) (⟨1209,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 z3_22_24_rrrlrrrb = true := by decide +kernel
def z3_22_24_rrrrlb : Bill := [⟨⟨144289522,228111941,256458581,348293076,205982505,294211565,318151564,414392701⟩,⟨33221169070410,41211068154595,32195028268129,40948633254725,31737794791162,40147732121673,30711653988880,39885297221803⟩⟩]
theorem z3_22_24_rrrrl : Q.admits grid (3,22,24) (⟨1167,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 z3_22_24_rrrrlb = true := by decide +kernel
def z3_22_24_rrrrrllb : Bill := [⟨⟨238615086,285715448,306145647,355497028,312898703,362475186,380429265,432256766⟩,⟨41211068154595,45206017696687,41079850704660,45265726722355,40147732121673,44352700786928,40016514671738,44412409812596⟩⟩]
theorem z3_22_24_rrrrrll : Q.admits grid (3,22,24) (⟨1210,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 z3_22_24_rrrrrllb = true := by decide +kernel
theorem z3_22_24_rrrrrlr : Q.admits grid (3,22,24) (⟨1210,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_22_24_rrrrrr : Q.admits grid (3,22,24) (⟨1190,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_23_23_ : Q.admits grid (3,23,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_23_24_ll : Q.admits grid (3,23,24) (⟨1089,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_23_24_lr : Q.admits grid (3,23,24) (⟨1096,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_23_24_rl : Q.admits grid (3,23,24) (⟨1101,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z3_23_24_rrllb : Bill := [⟨⟨82119806,250023588,177755880,361599008,132615653,308935410,228251727,420510829⟩,⟨14580052295105,32069301268325,11544306640280,30693834975726,12475907586815,30841784063290,9440161931991,29466317770691⟩⟩]
theorem z3_23_24_rrll : Q.admits grid (3,23,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.left) 0 1 z3_23_24_rrllb = true := by decide +kernel
theorem z3_23_24_rrlr : Q.admits grid (3,23,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_23_24_rrr : Q.admits grid (3,23,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
