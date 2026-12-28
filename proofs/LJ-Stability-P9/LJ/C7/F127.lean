import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z13_21_22_ : Q.admits grid (13,21,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_21_23_ : Q.admits grid (13,21,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z13_21_24_lllllb : Bill := [⟨⟨3753065,1755182,3753065,1591309,3753065,1696656,3753065,1532783⟩,⟨1674145140775,2049321763249,-5256475363,451449050906,1577871772627,1968944453362,-91782275886,380331343013⟩⟩,⟨⟨31328760131,14658043298,31328760131,13290657834,31328760131,14169691347,31328760131,12802305883⟩,⟨4208945678980,4314899156358,4001190401531,4176396382536,3877182786674,3992093481915,3681058333354,3864639290307⟩⟩]
theorem z13_21_24_lllll : Q.admits grid (13,21,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z13_21_24_lllllb = true := by decide +kernel
def z13_21_24_llllrlb : Bill := [⟨⟨1755182,756240,1591309,510431,1696656,668451,1532783,422642⟩,⟨2072189904348,2257576351980,444819465112,670703159945,1990112504523,2183607798306,372166892241,605943712686⟩⟩,⟨⟨14658043298,6322684881,13290657834,4271606686,14169691347,5590156954,12802305883,3539078759⟩,⟨4318071342862,4365235879201,4176457096362,4257453866797,3990775930808,4042495008429,3860327684596,3945623422856⟩⟩]
theorem z13_21_24_llllrl : Q.admits grid (13,21,24) (⟨1175,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z13_21_24_llllrlb = true := by decide +kernel
def z13_21_24_llllrrllb : Bill := [⟨⟨756240,506505,510431,240212,668451,411400,422642,145107⟩,⟨2296529642428,2343577963814,665320030592,722669270213,2220145711028,2269278846741,598393379171,657775467297⟩⟩,⟨⟨6322684881,4238845277,4271606686,2016843899,5590156954,3445273356,3539078759,1223271978⟩,⟨4366881869349,4378088844490,4257495550847,4277098706735,4041557269192,4053912656335,3943147834428,3963839086585⟩⟩]
theorem z13_21_24_llllrrll : Q.admits grid (13,21,24) (⟨1217,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 z13_21_24_llllrrllb = true := by decide +kernel
theorem z13_21_24_llllrrlr : Q.admits grid (13,21,24) (⟨1217,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_21_24_llllrrr : Q.admits grid (13,21,24) (⟨1197,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_21_24_lllr : Q.admits grid (13,21,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_21_24_llr : Q.admits grid (13,21,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_21_24_lr : Q.admits grid (13,21,24) (⟨1101,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_21_24_rll : Q.admits grid (13,21,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_21_24_rlr : Q.admits grid (13,21,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_21_24_rrl : Q.admits grid (13,21,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_21_24_rrrl : Q.admits grid (13,21,24) (⟨1154,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_21_24_rrrr : Q.admits grid (13,21,24) (⟨1155,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_22_ : Q.admits grid (13,22,22) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_22_23_ : Q.admits grid (13,22,23) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z13_22_24_lllllb : Bill := [⟨⟨3753065,1591566,3753065,1302202,3753065,1531282,3753065,1241918⟩,⟨142743215639,454645033238,-2214523213171,-1789729627980,85648465396,408348438192,-2256024108920,-1821307672872⟩⟩,⟨⟨31328760131,13292796964,31328760131,10878292265,31328760131,12789775152,31328760131,10375270452⟩,⟨4001918967312,4175734333273,3148024761332,3467310418071,3684045129900,3866314326982,2856938548697,3183174410610⟩⟩]
theorem z13_22_24_lllll : Q.admits grid (13,22,24) (⟨1156,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z13_22_24_lllllb = true := by decide +kernel
def z13_22_24_llllrllb : Bill := [⟨⟨1591566,1051191,1302202,689486,1531282,975836,1241918,614131⟩,⟨477518465226,571118707908,-2278961169687,-2151676597408,419428361042,516359155929,-2319037111833,-2188666399886⟩⟩,⟨⟨13292796964,8783806172,10878292265,5765675298,12789775152,8155028907,10375270452,5136898033⟩,⟨4176609795095,4217466919742,3457217241794,3533566364989,3862641861851,3905660406524,3168815655061,3246979319220⟩⟩]
theorem z13_22_24_llllrll : Q.admits grid (13,22,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 z13_22_24_llllrllb = true := by decide +kernel
def z13_22_24_llllrlrlb : Bill := [⟨⟨1051191,781003,689486,383128,975836,698113,614131,300238⟩,⟨574248202163,623780601102,-2326998853752,-2259670041690,515378365065,566687415227,-2366960767191,-2297981663930⟩⟩,⟨⟨8783806172,6529310776,5765675298,3209366815,8155028907,5837655784,5136898033,2517711823⟩,⟨4217597136182,4237659332806,3529613805438,3567317440351,3904043892295,3925194972589,3241387027584,3280010291578⟩⟩]
theorem z13_22_24_llllrlrl : Q.admits grid (13,22,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z13_22_24_llllrlrlb = true := by decide +kernel
def z13_22_24_llllrlrrlb : Bill := [⟨⟨781003,510816,582066,293793,698113,420390,499175,203367⟩,⟨624521050789,675274263006,-806050778943,-746500310598,565481660463,618065144395,-856018509684,-794693700494⟩⟩,⟨⟨6529310776,4274815380,4869338796,2463936856,5837655784,3520282662,4177683804,1709404137⟩,⟨4237691105608,4257485200926,3971396637036,3999561821237,3924364310406,3945251664294,3669906833661,3699092296041⟩⟩]
theorem z13_22_24_llllrlrrl : Q.admits grid (13,22,24) (⟨1240,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 z13_22_24_llllrlrrlb = true := by decide +kernel
theorem z13_22_24_llllrlrrr : Q.admits grid (13,22,24) (⟨1241,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
def z13_22_24_llllrrllllb : Bill := [⟨⟨510816,375722,293793,149657,420390,281528,203367,55463⟩,⟨675991660378,701985008596,-785324106386,-754826908568,616918932508,643853385803,-835137108751,-803727077740⟩⟩,⟨⟨4274815380,3147567683,2463936856,1261235886,3520282662,2361596101,1709404137,475264304⟩,⟨4257516274711,4267319853801,3998772989622,4012751483226,3944431741479,3954783917631,3697476686022,3711967784751⟩⟩]
theorem z13_22_24_llllrrllll : Q.admits grid (13,22,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 z13_22_24_llllrrllllb = true := by decide +kernel
def z13_22_24_llllrrlllrlb : Bill := [⟨⟨375722,240628,262689,123074,281528,142667,168496,25113⟩,⟨702160168234,728436937002,-21533681096,6980650480,643119043475,670349733258,-76059746580,-46604668893⟩⟩,⟨⟨3147567683,2020319985,2204401784,1039427450,2361596101,1202909539,1418430203,222017005⟩,⟨4267327503563,4277063258264,4157933985798,4169704280305,3954369996083,3964655406405,3850656993895,3862960368326⟩⟩]
theorem z13_22_24_llllrrlllrl : Q.admits grid (13,22,24) (⟨1282,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 z13_22_24_llllrrlllrlb = true := by decide +kernel
theorem z13_22_24_llllrrlllrr : Q.admits grid (13,22,24) (⟨1283,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_llllrrllr : Q.admits grid (13,22,24) (⟨1242,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_llllrrlr : Q.admits grid (13,22,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_llllrrr : Q.admits grid (13,22,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_lllr : Q.admits grid (13,22,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_llr : Q.admits grid (13,22,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_lrl : Q.admits grid (13,22,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_22_24_lrr : Q.admits grid (13,22,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_rll : Q.admits grid (13,22,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_22_24_rlr : Q.admits grid (13,22,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_rrll : Q.admits grid (13,22,24) (⟨1155,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_22_24_rrlrll : Q.admits grid (13,22,24) (⟨1197,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_22_24_rrlrlr : Q.admits grid (13,22,24) (⟨1197,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_rrlrrl : Q.admits grid (13,22,24) (⟨1198,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_22_24_rrlrrr : Q.admits grid (13,22,24) (⟨1198,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_22_24_rrrl : Q.admits grid (13,22,24) (⟨1157,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_22_24_rrrr : Q.admits grid (13,22,24) (⟨1158,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_23_23_ : Q.admits grid (13,23,23) (⟨828,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z13_23_24_lll : Q.admits grid (13,23,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_23_24_llrl : Q.admits grid (13,23,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_23_24_llrr : Q.admits grid (13,23,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_23_24_lrl : Q.admits grid (13,23,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_23_24_lrrl : Q.admits grid (13,23,24) (⟨1158,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_23_24_lrrr : Q.admits grid (13,23,24) (⟨1160,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z13_23_24_rl : Q.admits grid (13,23,24) (⟨1103,22⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_23_24_rrl : Q.admits grid (13,23,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z13_23_24_rrr : Q.admits grid (13,23,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_14_14_ : Q.admits grid (14,14,14) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_15_ : Q.admits grid (14,14,15) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_16_ : Q.admits grid (14,14,16) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_17_ : Q.admits grid (14,14,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_18_ : Q.admits grid (14,14,18) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_19_ : Q.admits grid (14,14,19) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_20_ : Q.admits grid (14,14,20) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_21_ : Q.admits grid (14,14,21) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_22_ : Q.admits grid (14,14,22) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_23_ : Q.admits grid (14,14,23) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_14_24_l : Q.admits grid (14,14,24) (⟨1068,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_14_24_rll : Q.admits grid (14,14,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z14_14_24_rlr : Q.admits grid (14,14,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_14_24_rr : Q.admits grid (14,14,24) (⟨1102,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z14_15_15_ : Q.admits grid (14,15,15) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_15_16_ : Q.admits grid (14,15,16) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_15_17_ : Q.admits grid (14,15,17) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_15_18_ : Q.admits grid (14,15,18) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_15_19_ : Q.admits grid (14,15,19) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_15_20_ : Q.admits grid (14,15,20) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_15_21_ : Q.admits grid (14,15,21) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_15_22_ : Q.admits grid (14,15,22) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z14_15_23_ : Q.admits grid (14,15,23) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
