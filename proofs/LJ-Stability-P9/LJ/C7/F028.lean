import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z3_14_22_ : Q.admits grid (3,14,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_14_23_ : Q.admits grid (3,14,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_14_24_l : Q.admits grid (3,14,24) (⟨1053,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_14_24_rll : Q.admits grid (3,14,24) (⟨1103,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_14_24_rlr : Q.admits grid (3,14,24) (⟨1105,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_14_24_rr : Q.admits grid (3,14,24) (⟨1087,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_15_15_ : Q.admits grid (3,15,15) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_15_16_ : Q.admits grid (3,15,16) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_15_17_ : Q.admits grid (3,15,17) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_15_18_ : Q.admits grid (3,15,18) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_15_19_ : Q.admits grid (3,15,19) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_15_20_ : Q.admits grid (3,15,20) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_15_21_l : Q.admits grid (3,15,21) (⟨842,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_15_21_rb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨2639029816165,1243913113210,2969001682029,1770096060144,2769400601365,1484592391818,3071771060241,1974058467747⟩⟩]
theorem z3_15_21_r : Q.admits grid (3,15,21) (⟨842,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_15_21_rb = true := by decide +kernel
theorem z3_15_22_l : Q.admits grid (3,15,22) (⟨844,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_15_22_rb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨1266366899312,-2806183808241,1772791851813,-1897112535220,1497434230803,-2309412790511,1968601118454,-1457412487955⟩⟩]
theorem z3_15_22_r : Q.admits grid (3,15,22) (⟨845,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_15_22_rb = true := by decide +kernel
theorem z3_15_23_ : Q.admits grid (3,15,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_15_24_l : Q.admits grid (3,15,24) (⟨1055,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_15_24_rll : Q.admits grid (3,15,24) (⟨1104,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_15_24_rlrll : Q.admits grid (3,15,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_15_24_rlrlr : Q.admits grid (3,15,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_15_24_rlrr : Q.admits grid (3,15,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_15_24_rr : Q.admits grid (3,15,24) (⟨1089,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_16_16_ : Q.admits grid (3,16,16) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_16_17_ : Q.admits grid (3,16,17) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_16_18_ : Q.admits grid (3,16,18) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_16_19_ : Q.admits grid (3,16,19) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_16_20_ : Q.admits grid (3,16,20) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_16_21_l : Q.admits grid (3,16,21) (⟨843,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_16_21_rb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨2975632325464,1768709404142,3425850246625,2597412011994,3079090861286,1974030816022,3480724796207,2737389009002⟩⟩]
theorem z3_16_21_r : Q.admits grid (3,16,21) (⟨843,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_16_21_rb = true := by decide +kernel
theorem z3_16_22_l : Q.admits grid (3,16,22) (⟨846,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_16_22_rb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨1765045198454,-1737101742826,2524614686696,-258858258850,1951897795286,-1317452866013,2651967333960,64843105182⟩⟩]
theorem z3_16_22_r : Q.admits grid (3,16,22) (⟨846,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_16_22_rb = true := by decide +kernel
theorem z3_16_23_ : Q.admits grid (3,16,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_16_24_l : Q.admits grid (3,16,24) (⟨1057,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rll : Q.admits grid (3,16,24) (⟨1106,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rlrll : Q.admits grid (3,16,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rlrlrl : Q.admits grid (3,16,24) (⟨1171,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rlrlrrl : Q.admits grid (3,16,24) (⟨1192,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rlrlrrrl : Q.admits grid (3,16,24) (⟨1213,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rlrlrrrrl : Q.admits grid (3,16,24) (⟨1234,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rlrlrrrrrl : Q.admits grid (3,16,24) (⟨1255,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rlrlrrrrrr : Q.admits grid (3,16,24) (⟨1256,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rlrr : Q.admits grid (3,16,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_16_24_rr : Q.admits grid (3,16,24) (⟨1091,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_17_17_l : Q.admits grid (3,17,17) (⟨836,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_17_17_rb : Bill := [⟨⟨1767138117,1767138117,1767138117,1767138117,200007905069,200007905069,200007905069,200007905069⟩,⟨2397740496122,1463111581947,1463111581947,896941767444,2448529847845,1523780447649,1523780447649,953831593842⟩⟩,⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨2764703430254,2505441459359,2505441459359,2934874542758,2613741174437,2372945221678,2372945221678,2795314819113⟩⟩]
theorem z3_17_17_r : Q.admits grid (3,17,17) (⟨837,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_17_17_rb = true := by decide +kernel
theorem z3_17_18_l : Q.admits grid (3,17,18) (⟨838,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_17_18_rb : Bill := [⟨⟨1767138117,1767138117,1767138117,1767138117,200007905069,200007905069,200007905069,200007905069⟩,⟨562946573773,21303563866,397647734511,-4169719617,580824565494,48554794619,414391051179,16739242092⟩⟩,⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨2589620393584,3583870405690,1301998215874,2851134569549,2505521000287,3536967948859,1213395956947,2779063334040⟩⟩]
theorem z3_17_18_r : Q.admits grid (3,17,18) (⟨838,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_17_18_rb = true := by decide +kernel
theorem z3_17_19_l : Q.admits grid (3,17,19) (⟨840,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_17_19_rb : Bill := [⟨⟨1767138117,1767138117,1767138117,1767138117,200007905069,200007905069,200007905069,200007905069⟩,⟨21303563866,-660840135084,-4169719617,-554958628812,48554794619,-619344074575,16739242092,-524821529652⟩⟩,⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨3583870405690,3790052446780,2851134569549,3578587406448,3536967948859,3799679437842,2779063334040,3543137283589⟩⟩]
theorem z3_17_19_r : Q.admits grid (3,17,19) (⟨841,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_17_19_rb = true := by decide +kernel
theorem z3_17_20_l : Q.admits grid (3,17,20) (⟨842,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_17_20_rb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨3825819471771,3559630487353,3591612195875,3719705459116,3836189866359,3625212541033,3554056989327,3721773779021⟩⟩]
theorem z3_17_20_r : Q.admits grid (3,17,20) (⟨842,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_17_20_rb = true := by decide +kernel
theorem z3_17_21_l : Q.admits grid (3,17,21) (⟨844,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_17_21_rb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨3559630487353,2571560314367,3719705459116,3328736406628,3625212541033,2738324831503,3721773779021,3407218734259⟩⟩]
theorem z3_17_21_r : Q.admits grid (3,17,21) (⟨844,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_17_21_rb = true := by decide +kernel
theorem z3_17_22_l : Q.admits grid (3,17,22) (⟨846,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_17_22_rb : Bill := [⟨⟨1762342662,1762342662,1762342662,1762342662,199465146815,199465146815,199465146815,199465146815⟩,⟨2610505507510,-541650974653,3284056247707,1174779224559,2754766146841,-175222327443,3351815118604,1416431508882⟩⟩]
theorem z3_17_22_r : Q.admits grid (3,17,22) (⟨846,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z3_17_22_rb = true := by decide +kernel
theorem z3_17_23_l : Q.admits grid (3,17,23) (⟨849,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
def z3_17_23_rlb : Bill := [⟨⟨128116,8378810,128116,8378810,128116,8378810,128116,8378810⟩,⟨6868509383220,9039164461229,4321970028572,6667523201560,6330384734105,8616957842826,3743549736446,6185786800435⟩⟩,⟨⟨57386,3753065,57386,3753065,57386,3753065,57386,3753065⟩,⟨5604175106045,5052191276988,4923107759480,4651017356201,6698013801855,6331536251349,5952460415190,5835095456308⟩⟩,⟨⟨760131191,49712579942,760131191,49712579942,760131191,49712579942,760131191,49712579942⟩,⟨9587275041572,10231799825282,9146536264004,9928590255912,8784943746589,9520619408652,8312518929914,9170599244331⟩⟩,⟨⟨479033029,31328760131,479033029,31328760131,479033029,31328760131,479033029,31328760131⟩,⟨3522391274029,2521601759731,4060026781186,3229442369153,3985062857167,3097080976789,4483483963273,3746989149857⟩⟩]
theorem z3_17_23_rl : Q.admits grid (3,17,23) (⟨878,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 1 Cell.left) 0 1 z3_17_23_rlb = true := by decide +kernel
def z3_17_23_rrb : Bill := [⟨⟨128116,8378810,128116,8378810,128116,8378810,128116,8378810⟩,⟨4431269970476,6496770938491,2059212120048,4265547795091,3939534301057,6093214464352,1538456407646,3818952628355⟩⟩,⟨⟨57386,3753065,57386,3753065,57386,3753065,57386,3753065⟩,⟨4948243964143,4672059589179,4110074265690,4073098556592,5950866303029,5824454864759,5063405872823,5152392332877⟩⟩,⟨⟨760131191,49712579942,760131191,49712579942,760131191,49712579942,760131191,49712579942⟩,⟨9144825783029,9897843175097,8626216673729,9498940135065,8337155823089,9165123382491,7793880384381,8729638502472⟩⟩,⟨⟨479033029,31328760131,479033029,31328760131,479033029,31328760131,479033029,31328760131⟩,⟨4062710057558,3220689568714,4486577479290,3797561196518,4490903876721,3744682129897,4883243639323,4274796100231⟩⟩]
theorem z3_17_23_rr : Q.admits grid (3,17,23) (⟨879,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 1 Cell.right) 0 1 z3_17_23_rrb = true := by decide +kernel
def z3_17_24_lllb : Bill := [⟨⟨8378810,3745725,8378810,2616420,8378810,3213338,8378810,2084033⟩,⟨8271791514520,9355805615556,4251107515659,5871362977197,7960181647295,9261262765193,3847802590455,5696551036045⟩⟩,⟨⟨3753065,1677798,3753065,1171955,3753065,1439329,3753065,933487⟩,⟨5040228473860,4410724684891,4092740842511,3791281105553,6265388358559,5727285124633,5155594594956,4965760107618⟩⟩,⟨⟨49712579942,31204105613,49712579942,26692703376,49712579942,29077301701,49712579942,24565899464⟩,⟨10157184573276,10450511099902,9486906295301,10095212399958,9483625742066,9893458356874,8731270858476,9466310479309⟩⟩,⟨⟨31328760131,14012332658,31328760131,9791489370,31328760131,12022506537,31328760131,7801663249⟩,⟨2490309669550,1613025871610,3795383826243,3020875630788,3077126843691,2206703625100,4275472655487,3521124279208⟩⟩]
theorem z3_17_24_lll : Q.admits grid (3,17,24) (⟨1095,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z3_17_24_lllb = true := by decide +kernel
theorem z3_17_24_llr : Q.admits grid (3,17,24) (⟨1099,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_17_24_lr : Q.admits grid (3,17,24) (⟨1083,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rll : Q.admits grid (3,17,24) (⟨1108,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rlrllll : Q.admits grid (3,17,24) (⟨1193,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rlrlllrl : Q.admits grid (3,17,24) (⟨1214,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rlrlllrrll : Q.admits grid (3,17,24) (⟨1257,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rlrlllrrlrl : Q.admits grid (3,17,24) (⟨1277,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rlrlllrrlrr : Q.admits grid (3,17,24) (⟨1278,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rlrlllrrr : Q.admits grid (3,17,24) (⟨1236,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rlrllr : Q.admits grid (3,17,24) (⟨1172,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rlrlr : Q.admits grid (3,17,24) (⟨1152,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rlrr : Q.admits grid (3,17,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_17_24_rr : Q.admits grid (3,17,24) (⟨1092,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
end LJ.C7
