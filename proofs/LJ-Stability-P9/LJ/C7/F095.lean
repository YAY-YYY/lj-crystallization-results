import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z5_20_20_l : Q.admits grid (5,20,20) (⟨844,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z5_20_20_rb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨1848634600608,1503907626222,1503907626222,1443302355119,1782292875249,1442560376761,1442560376761,1380350225196⟩⟩]
theorem z5_20_20_r : Q.admits grid (5,20,20) (⟨844,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z5_20_20_rb = true := by decide +kernel
theorem z5_20_21_l : Q.admits grid (5,20,21) (⟨846,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z5_20_21_rb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨1640079234462,2365874586110,623490289032,1604777492994,1601764131237,2339077361944,584169966175,1571024428788⟩⟩]
theorem z5_20_21_r : Q.admits grid (5,20,21) (⟨846,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z5_20_21_rb = true := by decide +kernel
theorem z5_20_22_ll : Q.admits grid (5,20,22) (⟨875,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_20_22_lr : Q.admits grid (5,20,22) (⟨877,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z5_20_22_rb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨2365874586110,2634910638485,1604777492994,2340568646062,2339077361944,2649581631998,1571024428788,2337112325435⟩⟩]
theorem z5_20_22_r : Q.admits grid (5,20,22) (⟨848,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z5_20_22_rb = true := by decide +kernel
theorem z5_20_23_l : Q.admits grid (5,20,23) (⟨851,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z5_20_23_rb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨2750635507052,1267850469166,2382160744194,1563741163188,2768492501468,1380775682356,2378163569667,1637655665404⟩⟩]
theorem z5_20_23_r : Q.admits grid (5,20,23) (⟨851,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z5_20_23_rb = true := by decide +kernel
theorem z5_20_24_ll : Q.admits grid (5,20,24) (⟨1082,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_20_24_lrll : Q.admits grid (5,20,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_20_24_lrlrl : Q.admits grid (5,20,24) (⟨1151,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z5_20_24_lrlrrb : Bill := [⟨⟨27774646,333084221,343899078,677947238,166869396,484823949,482993828,829686965⟩,⟨8989771991515,9295006700967,8434393441020,8811176086550,8572276061540,8900140141636,8015932309819,8415993352017⟩⟩]
theorem z5_20_24_lrlrr : Q.admits grid (5,20,24) (⟨1151,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 z5_20_24_lrlrrb = true := by decide +kernel
def z5_20_24_lrrb : Bill := [⟨⟨333084221,938362533,504007541,1166260292,408290482,1038637547,579213802,1266535307⟩,⟨9250072532824,10434881512015,8690547668721,10174124112650,8799945064336,10080477225309,8240085982743,9822756594116⟩⟩]
theorem z5_20_24_lrr : Q.admits grid (5,20,24) (⟨1111,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 z5_20_24_lrrb = true := by decide +kernel
def z5_20_24_rllllb : Bill := [⟨⟨1214986983,1188338570,1174852628,1145695817,1197327867,1169575758,1157193511,1126933006⟩,⟨10440131679126,10681225803793,10167201493290,10480516550063,10074752033499,10338896217529,9804893261670,10142308437425⟩⟩]
theorem z5_20_24_rllll : Q.admits grid (5,20,24) (⟨1155,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z5_20_24_rllllb = true := by decide +kernel
def z5_20_24_rlllrlb : Bill := [⟨⟨1238755775,1161149557,1176663096,1095404367,1184114218,1103293790,1122021538,1037548600⟩,⟨10686859563536,10912222030980,10589900001105,10851383329673,10328230515813,10576801586927,10233234121932,10518536411086⟩⟩]
theorem z5_20_24_rlllrl : Q.admits grid (5,20,24) (⟨1176,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 z5_20_24_rlllrlb = true := by decide +kernel
def z5_20_24_rlllrrb : Bill := [⟨⟨1257773169,1066266305,1111435977,911321042,1128996440,929914474,982659247,774969211⟩,⟨10589828073701,10851399888193,10469060889621,10767260390199,10233075583063,10518470977649,10114535002924,10437117551328⟩⟩]
theorem z5_20_24_rlllrr : Q.admits grid (5,20,24) (⟨1177,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 z5_20_24_rlllrrb = true := by decide +kernel
def z5_20_24_rllrllb : Bill := [⟨⟨1262524568,1052781709,1084837981,865223645,1106160372,887730612,928473785,700172548⟩,⟨10913573782927,11106393625485,10851624699496,11079791576394,10575793571139,10791153918491,10516424112927,10767803774542⟩⟩]
theorem z5_20_24_rllrll : Q.admits grid (5,20,24) (⟨1177,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.left) 0 1 z5_20_24_rllrllb = true := by decide +kernel
def z5_20_24_rllrlrb : Bill := [⟨⟨1268618462,944079625,1006039073,666912492,1037548600,700172548,774969211,423005415⟩,⟨10851573586584,11078607439178,10766846619497,11029626552337,10517457542751,10767643956852,10435519986617,10722070401165⟩⟩]
theorem z5_20_24_rllrlr : Q.admits grid (5,20,24) (⟨1177,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 1 z5_20_24_rllrlrb = true := by decide +kernel
def z5_20_24_rllrrb : Bill := [⟨⟨137643165,102709480,75165764,36943795,110153108,73772578,47675708,8006894⟩,⟨2748962371158,6012464303770,-378588675611,3192104496384,102801814948,3501467892888,-3024749231821,681108085502⟩⟩,⟨⟨1221246758,911295665,666912492,327785912,977339681,654551374,423005415,71041620⟩,⟨11117597558805,11282646641646,11031819394923,11267627682021,10791282641150,10978602377138,10712242767752,10971767032432⟩⟩]
theorem z5_20_24_rllrr : Q.admits grid (5,20,24) (⟨1157,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 z5_20_24_rllrrb = true := by decide +kernel
theorem z5_20_24_rlrlll : Q.admits grid (5,20,24) (⟨1178,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_20_24_rlrllr : Q.admits grid (5,20,24) (⟨1179,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_20_24_rlrlr : Q.admits grid (5,20,24) (⟨1158,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_20_24_rlrr : Q.admits grid (5,20,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_20_24_rrl : Q.admits grid (5,20,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_20_24_rrrl : Q.admits grid (5,20,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_20_24_rrrrll : Q.admits grid (5,20,24) (⟨1184,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z5_20_24_rrrrlrlb : Bill := [⟨⟨49390091,74597754,67779139,93579997,81754815,108006502,100143863,126988745⟩,⟨41910985562509,45174487495122,42050671518964,45390971261423,40886794750239,44285460828180,41026480706694,44501944594480⟩⟩]
theorem z5_20_24_rrrrlrl : Q.admits grid (5,20,24) (⟨1205,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 z5_20_24_rrrrlrlb = true := by decide +kernel
def z5_20_24_rrrrlrrllb : Bill := [⟨⟨68705116,84867656,91744173,108278311,88979486,105469032,112018543,128879687⟩,⟨42050671518964,43720821390194,42190357475420,43898906251572,41538576112829,43242517020390,41678262069284,43420601881768⟩⟩]
theorem z5_20_24_rrrrlrrll : Q.admits grid (5,20,24) (⟨1247,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 z5_20_24_rrrrlrrllb = true := by decide +kernel
def z5_20_24_rrrrlrrlrb : Bill := [⟨⟨84867656,101030196,108278311,124812448,105469032,121958578,128879687,145740830⟩,⟨43720821390194,45390971261423,43898906251572,45607455027724,43242517020390,44946457927952,43420601881768,45162941694252⟩⟩]
theorem z5_20_24_rrrrlrrlr : Q.admits grid (5,20,24) (⟨1247,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 z5_20_24_rrrrlrrlrb = true := by decide +kernel
theorem z5_20_24_rrrrlrrr : Q.admits grid (5,20,24) (⟨1226,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
def z5_20_24_rrrrrb : Bill := [⟨⟨58857956,122781689,101957715,168754764,96785744,163237995,139885502,209211071⟩,⟨38773259923116,45607455027724,38899036216335,46040422560325,37613904965517,44718428360781,37739681258736,45151395893383⟩⟩]
theorem z5_20_24_rrrrr : Q.admits grid (5,20,24) (⟨1163,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 z5_20_24_rrrrrb = true := by decide +kernel
theorem z5_21_21_l : Q.admits grid (5,21,21) (⟨847,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z5_21_21_rllb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨1260260015158,1355449279911,732285714189,952666252003,1206199142292,1303809920984,680646355262,900552419418⟩⟩]
theorem z5_21_21_rll : Q.admits grid (5,21,21) (⟨902,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 2 Cell.left) 1 Cell.left) 0 1 z5_21_21_rllb = true := by decide +kernel
def z5_21_21_rlrb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨1167081845064,391628765171,1604777492994,920039033844,1129527961330,353728763738,1571024428788,883840773766⟩⟩]
theorem z5_21_21_rlr : Q.admits grid (5,21,21) (⟨903,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 2 Cell.left) 1 Cell.right) 0 1 z5_21_21_rlrb = true := by decide +kernel
def z5_21_21_rrlb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨1167081845064,1604777492994,391628765171,920039033844,1129527961330,1571024428788,353728763738,883840773766⟩⟩]
theorem z5_21_21_rrl : Q.admits grid (5,21,21) (⟨903,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 z5_21_21_rrlb = true := by decide +kernel
def z5_21_21_rrrb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨1082175827543,872887674156,872887674156,773627478084,1035483550500,828281593777,828281593777,728569594580⟩⟩]
theorem z5_21_21_rrr : Q.admits grid (5,21,21) (⟨904,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 z5_21_21_rrrb = true := by decide +kernel
theorem z5_21_22_l : Q.admits grid (5,21,22) (⟨849,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z5_21_22_rllb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨1604777492994,2135078366375,920039033844,1613727381363,1571024428788,2113239490471,883840773766,1585637859676⟩⟩]
theorem z5_21_22_rll : Q.admits grid (5,21,22) (⟨904,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 2 Cell.left) 1 Cell.left) 0 1 z5_21_22_rllb = true := by decide +kernel
def z5_21_22_rlrb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨872887674156,176258726576,773627478084,274090408483,828281593777,141593300766,728569594580,234418760368⟩⟩]
theorem z5_21_22_rlr : Q.admits grid (5,21,22) (⟨905,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.right) 2 Cell.left) 1 Cell.right) 0 1 z5_21_22_rlrb = true := by decide +kernel
def z5_21_22_rrb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨2156595437335,2371966718938,942379792796,1499584876499,2133698565447,2368370753533,908632347644,1477092374733⟩⟩]
theorem z5_21_22_rr : Q.admits grid (5,21,22) (⟨878,29⟩ : Cfg) (chop (chop cube 0 Cell.right) 2 Cell.right) 0 1 z5_21_22_rrb = true := by decide +kernel
theorem z5_21_23_l : Q.admits grid (5,21,23) (⟨852,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z5_21_23_rb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨2359807273402,1665146293752,1507242406989,1580420711376,2356271758383,1728052890194,1485203468373,1605897613763⟩⟩]
theorem z5_21_23_r : Q.admits grid (5,21,23) (⟨852,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z5_21_23_rb = true := by decide +kernel
end LJ.C7
