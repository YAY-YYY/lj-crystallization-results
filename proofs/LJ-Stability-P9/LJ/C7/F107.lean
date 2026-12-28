import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
def z6_22_24_llllb : Bill := [⟨⟨49712579942,25480510537,49712579942,20898202952,49712579942,24869536192,49712579942,20287228608⟩,⟨2445065197985,3239407897937,-289247784225,828066190703,2162029262976,2979656126385,-567884636262,572564035570⟩⟩,⟨⟨31328760131,8657368372,31328760131,4370186429,31328760131,8085744113,31328760131,3798562169⟩,⟨5390459646315,5565158146886,3952431144163,4492849266190,5476707813742,5662081203362,4047150611471,4597955795287⟩⟩]
theorem z6_22_24_llll : Q.admits grid (6,22,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z6_22_24_llllb = true := by decide +kernel
def z6_22_24_lllrllb : Bill := [⟨⟨23598757873,18774472175,19949649648,14213086894,23112210110,18166287471,19463101885,13604902190⟩,⟨3253625822063,3452414751813,748891959986,1027931001995,2982852629856,3187590863146,482504498032,767464529750⟩⟩,⟨⟨47103500,24395073,29926759,2924146,44813268,21532283,27636526,61356⟩,⟨5565867201182,5595483467483,4487616727329,4602732249249,5662838309938,5694956549695,4592802165563,4710366630058⟩⟩]
theorem z6_22_24_lllrll : Q.admits grid (6,22,24) (⟨1170,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 z6_22_24_lllrllb = true := by decide +kernel
def z6_22_24_lllrlrb : Bill := [⟨⟨17980480460,14667832032,14848355473,10909282048,17562863795,14166692034,14430738808,10408142050⟩,⟨3451301792885,3646518483444,1032782275017,1306842598300,3187191411566,3388305565687,773020493787,1052956329097⟩⟩,⟨⟨16172901,9118216,9502662,1113929,15283536,8050978,8613297,46691⟩,⟨5594786804048,5618450345438,4606087690883,4712700690488,5694215398801,5720301144861,4713655361285,4822649479876⟩⟩]
theorem z6_22_24_lllrlr : Q.admits grid (6,22,24) (⟨1170,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 z6_22_24_lllrlrb = true := by decide +kernel
def z6_22_24_lllrrb : Bill := [⟨⟨14892910735,9215818335,11672279868,4921643846,14463493286,8643261736,11242862419,4349087247⟩,⟨3645855394594,4026659704368,1308513471615,1843393284811,3387924368658,3780401891436,1054905551846,1601437084640⟩⟩,⟨⟨11432897,7074742,8960503,3778217,11103244,6635205,8630850,3338680⟩,⟨5617635207268,5647406592899,4714904253539,4903694269606,5719441050335,5753835537961,4824790470239,5018163414702⟩⟩]
theorem z6_22_24_lllrr : Q.admits grid (6,22,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 z6_22_24_lllrrb = true := by decide +kernel
def z6_22_24_llrlllb : Bill := [⟨⟨9215818335,6377272134,4921643846,1546325834,8643261736,5733145961,4349087247,902199661⟩,⟨4042925668509,4231834547455,1824016672378,2089451525358,3792266633067,3987051489058,1577716313156,1849029123188⟩⟩,⟨⟨7074742,4895664,3778217,1187073,6635205,4401185,3338680,692595⟩,⟨5647471784164,5653691254622,4903607718921,4986279950177,5753904244272,5762333746186,5018081390767,5102967306345⟩⟩]
theorem z6_22_24_llrlll : Q.admits grid (6,22,24) (⟨1172,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z6_22_24_llrlllb = true := by decide +kernel
theorem z6_22_24_llrllr : Q.admits grid (6,22,24) (⟨1172,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_22_24_llrlr : Q.admits grid (6,22,24) (⟨1152,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_22_24_llrr : Q.admits grid (6,22,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_22_24_lrll : Q.admits grid (6,22,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_22_24_lrlrb : Bill := [⟨⟨550262788,867288639,850012252,1226987996,590229383,915248554,889978847,1274947910⟩,⟨6706345744963,7480521282873,4893058166140,5999353254897,6456851945584,7259090761239,4649858569660,5785060673467⟩⟩]
theorem z6_22_24_lrlr : Q.admits grid (6,22,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 z6_22_24_lrlrb = true := by decide +kernel
def z6_22_24_lrrlb : Bill := [⟨⟨1197246114,883309080,841051348,467748520,1149753478,827901006,793558712,412340445⟩,⟨7529297330110,8245526195989,6003951746466,7045790658778,7300666987808,8044704470059,5782593968951,6853436453648⟩⟩]
theorem z6_22_24_lrrl : Q.admits grid (6,22,24) (⟨1137,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 z6_22_24_lrrlb = true := by decide +kernel
theorem z6_22_24_lrrr : Q.admits grid (6,22,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_22_24_rll : Q.admits grid (6,22,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_22_24_rlr : Q.admits grid (6,22,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_22_24_rrlll : Q.admits grid (6,22,24) (⟨1165,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_22_24_rrllr : Q.admits grid (6,22,24) (⟨1166,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z6_22_24_rrlrlb : Bill := [⟨⟨105265289,209558921,213375566,326678387,134094696,240790778,242204973,357910244⟩,⟨10835907315610,19917059675083,8531362706521,18396971634907,9480667271796,18771008049646,7176122662707,17250920009470⟩⟩]
theorem z6_22_24_rrlrl : Q.admits grid (6,22,24) (⟨1166,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 0 1 z6_22_24_rrlrlb = true := by decide +kernel
def z6_22_24_rrlrrb : Bill := [⟨⟨210645777,292510398,302577955,391514282,235161025,318911434,327093203,417915318⟩,⟨19917059675083,28998212034556,18396971634907,28262580563293,18771008049646,28061348827496,17250920009470,27325717356233⟩⟩]
theorem z6_22_24_rrlrr : Q.admits grid (6,22,24) (⟨1167,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 z6_22_24_rrlrrb = true := by decide +kernel
theorem z6_22_24_rrrll : Q.admits grid (6,22,24) (⟨1167,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_22_24_rrrlrlb : Bill := [⟨⟨310381450,358330330,344383372,394599047,328515809,377673646,362517731,413942363⟩,⟨38030539296378,46327235086938,38054951845203,46743875920220,37302864507695,45808748716632,37327277056521,46225389549914⟩⟩]
theorem z6_22_24_rrrlrl : Q.admits grid (6,22,24) (⟨1189,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 z6_22_24_rrrlrlb = true := by decide +kernel
theorem z6_22_24_rrrlrrl : Q.admits grid (6,22,24) (⟨1210,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_22_24_rrrlrrrb : Bill := [⟨⟨437046126,422613924,416850041,401766352,426274880,411495219,406078795,390647648⟩,⟨42399413882712,46743875920220,42619940573765,47160516753501,41776333303217,46225389549914,41996859994270,46642030383195⟩⟩]
theorem z6_22_24_rrrlrrr : Q.admits grid (6,22,24) (⟨1211,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 z6_22_24_rrrlrrrb = true := by decide +kernel
def z6_22_24_rrrrllb : Bill := [⟨⟨352264266,378882531,368359813,396127760,360848558,388079986,376944104,405325215⟩,⟨28998212034556,38079364394029,28630396298924,38103776942854,28061348827496,37351689605346,27693533091864,37376102154171⟩⟩]
theorem z6_22_24_rrrrll : Q.admits grid (6,22,24) (⟨1189,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 1 Cell.left) 0 1 z6_22_24_rrrrllb = true := by decide +kernel
def z6_22_24_rrrrlrlb : Bill := [⟨⟨437898209,425538643,423569892,410698601,430256440,417623954,415928123,402783912⟩,⟨28630396298924,33367086620889,28262580563293,33195385027486,27693533091864,32534817623018,27325717356233,32363116029614⟩⟩]
theorem z6_22_24_rrrrlrl : Q.admits grid (6,22,24) (⟨1210,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 0 1 z6_22_24_rrrrlrlb = true := by decide +kernel
def z6_22_24_rrrrlrrlb : Bill := [⟨⟨428978795,414750660,420436985,405914305,419867531,405325215,411325721,396488860⟩,⟨33367086620889,38103776942854,33281235824187,38115983217266,32534817623018,37376102154171,32448966826316,37388308428583⟩⟩]
theorem z6_22_24_rrrrlrrl : Q.admits grid (6,22,24) (⟨1231,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 z6_22_24_rrrrlrrlb = true := by decide +kernel
def z6_22_24_rrrrlrrrb : Bill := [⟨⟨420436985,380000954,396653711,355397567,395068159,353757341,371284885,329153954⟩,⟨33281235824187,38115983217266,33195385027486,38128189491679,32448966826316,37388308428583,32363116029614,37400514702996⟩⟩]
theorem z6_22_24_rrrrlrrr : Q.admits grid (6,22,24) (⟨1231,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 z6_22_24_rrrrlrrrb = true := by decide +kernel
def z6_22_24_rrrrrlb : Bill := [⟨⟨432423370,336481284,370265180,270179215,399272335,301120180,337114145,234818111⟩,⟨38079364394029,47160516753501,38103776942854,47577157586783,37351689605346,46642030383195,37376102154171,47058671216477⟩⟩]
theorem z6_22_24_rrrrrl : Q.admits grid (6,22,24) (⟨1190,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 z6_22_24_rrrrrlb = true := by decide +kernel
def z6_22_24_rrrrrrb : Bill := [⟨⟨414750660,248182056,311303559,137838481,359578873,189332149,256131771,78988574⟩,⟨38103776942854,47577157586783,38128189491679,47993798420065,37376102154171,47058671216477,37400514702996,47475312049759⟩⟩]
theorem z6_22_24_rrrrrr : Q.admits grid (6,22,24) (⟨1190,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 z6_22_24_rrrrrrb = true := by decide +kernel
theorem z6_23_23_ : Q.admits grid (6,23,23) (⟨827,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_23_24_lll : Q.admits grid (6,23,24) (⟨1109,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_23_24_llrl : Q.admits grid (6,23,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_23_24_llrr : Q.admits grid (6,23,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_23_24_lrll : Q.admits grid (6,23,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_23_24_lrlrb : Bill := [⟨⟨1193795446,825943423,876068092,444670598,1153126345,777140501,835398991,395867677⟩,⟨4890727504849,5996482486210,2444211510313,3941474091677,4652774141565,5787978144284,2217376110378,3744274427475⟩⟩]
theorem z6_23_24_lrlr : Q.admits grid (6,23,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 z6_23_24_lrlrb = true := by decide +kernel
def z6_23_24_lrrlllb : Bill := [⟨⟨1265617275,890782926,877107379,469897205,1166158742,783036181,777648846,362150461⟩,⟨6001076675215,6534405246024,4990677760032,5619182143615,5785681402544,6333807214607,4780803550018,5424275114588⟩⟩]
theorem z6_23_24_lrrlll : Q.admits grid (6,23,24) (⟨1181,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 z6_23_24_lrrlllb = true := by decide +kernel
theorem z6_23_24_lrrllr : Q.admits grid (6,23,24) (⟨1182,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_23_24_lrrlr : Q.admits grid (6,23,24) (⟨1160,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_23_24_lrrr : Q.admits grid (6,23,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_23_24_rll : Q.admits grid (6,23,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_23_24_rlr : Q.admits grid (6,23,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_23_24_rrl : Q.admits grid (6,23,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_23_24_rrrlllb : Bill := [⟨⟨426894520,296531274,348074841,212081617,386538844,253293050,307719165,168843393⟩,⟨28201951098158,38063229350463,27665524895097,37952680626761,27389139805869,37468467327606,26852713602808,37357918603904⟩⟩]
theorem z6_23_24_rrrlll : Q.admits grid (6,23,24) (⟨1191,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 z6_23_24_rrrlllb = true := by decide +kernel
def z6_23_24_rrrllrb : Bill := [⟨⟨408984928,203322457,289785974,75609292,347955064,137933316,228756109,10220151⟩,⟨27665524895097,37952680626761,27129098692037,37842131903060,26852713602808,37357918603904,26316287399747,37247369880202⟩⟩]
theorem z6_23_24_rrrllr : Q.admits grid (6,23,24) (⟨1191,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 z6_23_24_rrrllrb = true := by decide +kernel
theorem z6_23_24_rrrlr : Q.admits grid (6,23,24) (⟨1171,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_23_24_rrrr : Q.admits grid (6,23,24) (⟨1149,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z7_7_7_ : Q.admits grid (7,7,7) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_8_ : Q.admits grid (7,7,8) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_9_ : Q.admits grid (7,7,9) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_10_ : Q.admits grid (7,7,10) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_11_ : Q.admits grid (7,7,11) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_12_ : Q.admits grid (7,7,12) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_13_ : Q.admits grid (7,7,13) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_14_ : Q.admits grid (7,7,14) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_15_ : Q.admits grid (7,7,15) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_16_ : Q.admits grid (7,7,16) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_17_ : Q.admits grid (7,7,17) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_18_ : Q.admits grid (7,7,18) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_19_ : Q.admits grid (7,7,19) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_20_ : Q.admits grid (7,7,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_21_ : Q.admits grid (7,7,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_22_ : Q.admits grid (7,7,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_7_23_l : Q.admits grid (7,7,23) (⟨846,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z7_7_23_rl : Q.admits grid (7,7,23) (⟨875,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z7_7_23_rrlb : Bill := [⟨⟨5740367,8524099,5740367,8524099,5740367,8524099,5740367,8524099⟩,⟨108563228932013,113978821360420,98687298069040,104102890497447,98687298069040,104102890497447,88811367206067,94226959634474⟩⟩,⟨⟨4253463,6316137,4253463,6316137,4253463,6316137,4253463,6316137⟩,⟨53452007598459,58867600026866,43576076735486,48991669163893,43576076735486,48991669163893,33700145872513,39115738300921⟩⟩]
theorem z7_7_23_rrl : Q.admits grid (7,7,23) (⟨919,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 19540012413243563388852508399391580589135012239022149411644462041613511086729210339459047450366055481687536085883075465469831493979566888571036612847819924354553222656250000000000000000000000000000000 51947 z7_7_23_rrlb = true := by decide +kernel
def z7_7_23_rrrb : Bill := [⟨⟨8524099,11307831,8524099,11307831,8524099,11307831,8524099,11307831⟩,⟨113978821360420,119394413788827,104102890497447,109518482925854,104102890497447,109518482925854,94226959634474,99642552062881⟩⟩,⟨⟨6316137,8378810,6316137,8378810,6316137,8378810,6316137,8378810⟩,⟨58867600026866,64283192455273,48991669163893,54407261592300,48991669163893,54407261592300,39115738300921,44531330729328⟩⟩]
theorem z7_7_23_rrr : Q.admits grid (7,7,23) (⟨914,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 4557918580506268444126641692200015947367076855209086588322265457646698560363063702572153263791753449697485881973853554822650797647849283350447212578728795051574707031250000000000000000000000000000000 1001 z7_7_23_rrrb = true := by decide +kernel
def z7_7_24_b : Bill := [⟨⟨11307831,437762,11307831,5972967,11307831,5972967,11307831,11508172⟩,⟨119394413788827,100000000000000,109518482925854,100000000000000,109518482925854,100000000000000,99642552062881,100000000000000⟩⟩,⟨⟨8137356,991928,8137356,4630489,8137356,4630489,8137356,8269050⟩,⟨64283192455273,44888778666446,54407261592300,44888778666446,54407261592300,44888778666446,44531330729328,44888778666446⟩⟩]
theorem z7_7_24_ : Q.admits grid (7,7,24) (⟨1042,22⟩ : Cfg) cube 6121911177149020526021542385683186074165229478240156371216609062204497976768797793144486579230020080202444496398587191833781037098589167683086804584736316170158299958458995118581597822312204421298182435794210305810630540514801569255915520000000000000000000000000000 1001 z7_7_24_b = true := by decide +kernel
theorem z7_8_8_ : Q.admits grid (7,8,8) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_8_9_ : Q.admits grid (7,8,9) (⟨789,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_8_10_ : Q.admits grid (7,8,10) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_8_11_ : Q.admits grid (7,8,11) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z7_8_12_ : Q.admits grid (7,8,12) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
