import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z10_20_24_ll : Q.admits grid (10,20,24) (⟨1088,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_20_24_lr : Q.admits grid (10,20,24) (⟨1095,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_20_24_rlll : Q.admits grid (10,20,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_20_24_rllr : Q.admits grid (10,20,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_20_24_rlr : Q.admits grid (10,20,24) (⟨1123,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_20_24_rrl : Q.admits grid (10,20,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_20_24_rrr : Q.admits grid (10,20,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_21_21_ : Q.admits grid (10,21,21) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_21_22_ : Q.admits grid (10,21,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_21_23_ : Q.admits grid (10,21,23) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z10_21_24_llllb : Bill := [⟨⟨3753065,693083,3753065,384510,3753065,362469,3753065,53896⟩,⟨1102963375169,1407980707803,19087024865,425115694723,1255205373499,1612104242647,180842856350,638258822921⟩⟩,⟨⟨31328760131,5795687059,31328760131,3220894826,31328760131,3036981095,31328760131,462188862⟩,⟨5934804603096,6021094730967,5607634824616,5850181254510,5581386329552,5716750798867,5274198782326,5564781484800⟩⟩]
theorem z10_21_24_llll : Q.admits grid (10,21,24) (⟨1129,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z10_21_24_llllb = true := by decide +kernel
theorem z10_21_24_lllr : Q.admits grid (10,21,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_21_24_llr : Q.admits grid (10,21,24) (⟨1113,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_21_24_lr : Q.admits grid (10,21,24) (⟨1097,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_21_24_rlll : Q.admits grid (10,21,24) (⟨1143,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_21_24_rllr : Q.admits grid (10,21,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_21_24_rlr : Q.admits grid (10,21,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_21_24_rrl : Q.admits grid (10,21,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_21_24_rrr : Q.admits grid (10,21,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_22_22_ : Q.admits grid (10,22,22) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_22_23_ : Q.admits grid (10,22,23) (⟨827,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z10_22_24_lllllb : Bill := [⟨⟨3753065,2070848,3753065,1797918,3753065,1900267,3753065,1627337⟩,⟨19087024865,227371329485,-2228869161869,-1915034048926,180842856350,415539460362,-2035140520937,-1696304081945⟩⟩,⟨⟨31328760131,17292019450,31328760131,15014639346,31328760131,15868656885,31328760131,13591276781⟩,⟨5607634824616,5740349993008,4404748333958,4709711323318,5274198782326,5431486002932,4138465883896,4465037409589⟩⟩]
theorem z10_22_24_lllll : Q.admits grid (10,22,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z10_22_24_lllllb = true := by decide +kernel
def z10_22_24_llllrlb : Bill := [⟨⟨2070848,1229739,1797918,820344,1900267,973867,1627337,564472⟩,⟨209931393403,348145599953,-2740617354287,-2532356919122,462300878541,618622476666,-2446362228691,-2220870645681⟩⟩,⟨⟨17292019450,10273649110,15014639346,6857578954,15868656885,8138605262,13591276781,4722535106⟩,⟨5751371543782,5810454207984,4701221992550,4843863590497,5433234261611,5504664522670,4448147623423,4601775708096⟩⟩]
theorem z10_22_24_llllrl : Q.admits grid (10,22,24) (⟨1175,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z10_22_24_llllrlb = true := by decide +kernel
theorem z10_22_24_llllrr : Q.admits grid (10,22,24) (⟨1175,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_22_24_lllr : Q.admits grid (10,22,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_22_24_llrl : Q.admits grid (10,22,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_22_24_llrr : Q.admits grid (10,22,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_22_24_lr : Q.admits grid (10,22,24) (⟨1100,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_22_24_rll : Q.admits grid (10,22,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_22_24_rlr : Q.admits grid (10,22,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_22_24_rrl : Q.admits grid (10,22,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_22_24_rrr : Q.admits grid (10,22,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_23_23_l : Q.admits grid (10,23,23) (⟨856,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
def z10_23_23_rb : Bill := [⟨⟨479033029,479033029,31328760131,31328760131,479033029,479033029,31328760131,31328760131⟩,⟨3796973358704,1997662012552,4184561353515,2594452991824,3657951175910,1966350771976,4033740057918,2530495970549⟩⟩]
theorem z10_23_23_r : Q.admits grid (10,23,23) (⟨857,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 z10_23_23_rb = true := by decide +kernel
theorem z10_23_24_llll : Q.admits grid (10,23,24) (⟨1136,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_23_24_lllrl : Q.admits grid (10,23,24) (⟨1160,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_23_24_lllrr : Q.admits grid (10,23,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_23_24_llr : Q.admits grid (10,23,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_23_24_lrl : Q.admits grid (10,23,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_23_24_lrrl : Q.admits grid (10,23,24) (⟨1154,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_23_24_lrrr : Q.admits grid (10,23,24) (⟨1156,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_23_24_rll : Q.admits grid (10,23,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_23_24_rlr : Q.admits grid (10,23,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_23_24_rrl : Q.admits grid (10,23,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_23_24_rrrl : Q.admits grid (10,23,24) (⟨1154,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_23_24_rrrr : Q.admits grid (10,23,24) (⟨1156,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_11_11_ : Q.admits grid (11,11,11) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_12_ : Q.admits grid (11,11,12) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_13_ : Q.admits grid (11,11,13) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_14_ : Q.admits grid (11,11,14) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_15_ : Q.admits grid (11,11,15) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_16_ : Q.admits grid (11,11,16) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_17_ : Q.admits grid (11,11,17) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z11_11_18_llb : Bill := [⟨⟨0,0,0,0,196938410677,196938410677,196938410677,196938410677⟩,⟨1996459351140,-109004451746,2284835233964,303324894739,2220672224152,214939995826,2488224338575,596334670621⟩⟩,⟨⟨0,0,0,0,196912863334,196912863334,196912863334,196912863334⟩,⟨3298007174154,2235730805991,3109346318753,2165294096895,3466083264273,2498928725818,3257561146674,2398987192542⟩⟩,⟨⟨0,0,196938410677,196938410677,0,0,196938410677,196938410677⟩,⟨1996459351140,-109004451746,2220672224152,214939995826,2284835233964,303324894739,2488224338575,596334670621⟩⟩,⟨⟨0,0,196912863334,196912863334,0,0,196912863334,196912863334⟩,⟨3298007174154,2235730805991,3466083264273,2498928725818,3109346318753,2165294096895,3257561146674,2398987192542⟩⟩]
theorem z11_11_18_ll : Q.admits grid (11,11,18) (⟨866,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 1 Cell.left) 0 1 z11_11_18_llb = true := by decide +kernel
def z11_11_18_lrb : Bill := [⟨⟨0,0,0,0,196938410677,196938410677,196938410677,196938410677⟩,⟨2340872097299,292366775223,2556472557075,631023420737,2551220426762,595313619505,2748880446379,906264639264⟩⟩,⟨⟨0,0,0,0,196912863334,196912863334,196912863334,196912863334⟩,⟨3103927268577,2166836351773,2841878557622,2017615369963,3250997624985,2398808414557,2972499687111,2224184704557⟩⟩,⟨⟨196938410677,196938410677,0,0,196938410677,196938410677,0,0⟩,⟨2272966988989,202237754813,2486319365004,508511243064,2548656958533,595396707028,2743931698602,874379352115⟩⟩,⟨⟨196912863334,196912863334,0,0,196912863334,196912863334,0,0⟩,⟨3473710929340,2499865369732,3626064787914,2738653047755,3263406292689,2398828611981,3398944606508,2612230758622⟩⟩]
theorem z11_11_18_lr : Q.admits grid (11,11,18) (⟨866,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 1 Cell.right) 0 1 z11_11_18_lrb = true := by decide +kernel
def z11_11_18_rlb : Bill := [⟨⟨196938410677,196938410677,196938410677,196938410677,0,0,0,0⟩,⟨2272966988989,202237754813,2548656958533,595396707028,2486319365004,508511243064,2743931698602,874379352115⟩⟩,⟨⟨196912863334,196912863334,196912863334,196912863334,0,0,0,0⟩,⟨3473710929340,2499865369732,3263406292689,2398828611981,3626064787914,2738653047755,3398944606508,2612230758622⟩⟩,⟨⟨0,0,196938410677,196938410677,0,0,196938410677,196938410677⟩,⟨2340872097299,292366775223,2551220426762,595313619505,2556472557075,631023420737,2748880446379,906264639264⟩⟩,⟨⟨0,0,196912863334,196912863334,0,0,196912863334,196912863334⟩,⟨3103927268577,2166836351773,3250997624985,2398808414557,2841878557622,2017615369963,2972499687111,2224184704557⟩⟩]
theorem z11_11_18_rl : Q.admits grid (11,11,18) (⟨866,29⟩ : Cfg) (chop (chop cube 0 Cell.right) 1 Cell.left) 0 1 z11_11_18_rlb = true := by decide +kernel
def z11_11_18_rrb : Bill := [⟨⟨196938410677,196938410677,196938410677,196938410677,0,0,0,0⟩,⟨2624781133512,591274754976,2829605619871,913797674033,2828194005290,881767746469,3017411724758,1179699960346⟩⟩,⟨⟨196912863334,196912863334,196912863334,196912863334,0,0,0,0⟩,⟨3256947481918,2398985553407,2976300634776,2222850781843,3391394434206,2610756594422,3096889326054,2412786140094⟩⟩,⟨⟨196938410677,196938410677,0,0,196938410677,196938410677,0,0⟩,⟨2624781133512,591274754976,2828194005290,881767746469,2829605619871,913797674033,3017411724758,1179699960346⟩⟩,⟨⟨196912863334,196912863334,0,0,196912863334,196912863334,0,0⟩,⟨3256947481918,2398985553407,3391394434206,2610756594422,2976300634776,2222850781843,3096889326054,2412786140094⟩⟩]
theorem z11_11_18_rr : Q.admits grid (11,11,18) (⟨866,29⟩ : Cfg) (chop (chop cube 0 Cell.right) 1 Cell.right) 0 1 z11_11_18_rrb = true := by decide +kernel
def z11_11_19_llb : Bill := [⟨⟨0,0,0,0,196912863334,196912863334,196912863334,196912863334⟩,⟨2128883832389,1054581661384,2081777479939,1102068064635,2338821009541,1350365537860,2267848527781,1366038124777⟩⟩,⟨⟨0,0,196912863334,196912863334,0,0,196912863334,196912863334⟩,⟨2131401576698,1054109805367,2341930548487,1350715436805,2084070941799,1101625314838,2270669853307,1366331909246⟩⟩]
theorem z11_11_19_ll : Q.admits grid (11,11,19) (⟨868,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 1 Cell.left) 0 1 z11_11_19_llb = true := by decide +kernel
def z11_11_19_lrb : Bill := [⟨⟨0,0,0,0,196912863334,196912863334,196912863334,196912863334⟩,⟨2072430436149,1103538573543,1961951389093,1082137310165,2256415237630,1364596705779,2125467936961,1315476933871⟩⟩,⟨⟨196912863334,196912863334,0,0,196912863334,196912863334,0,0⟩,⟨2373958017731,1352703976090,2569190497277,1627197934998,2299512161226,1367656488177,2473691319291,1613931905851⟩⟩]
theorem z11_11_19_lr : Q.admits grid (11,11,19) (⟨868,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 1 Cell.right) 0 1 z11_11_19_lrb = true := by decide +kernel
def z11_11_19_rlb : Bill := [⟨⟨196912863334,196912863334,196912863334,196912863334,0,0,0,0⟩,⟨2373958017731,1352703976090,2299512161226,1367656488177,2569190497277,1627197934998,2473691319291,1613931905851⟩⟩,⟨⟨0,0,196912863334,196912863334,0,0,196912863334,196912863334⟩,⟨2072430436149,1103538573543,2256415237630,1364596705779,1961951389093,1082137310165,2125467936961,1315476933871⟩⟩]
theorem z11_11_19_rl : Q.admits grid (11,11,19) (⟨868,29⟩ : Cfg) (chop (chop cube 0 Cell.right) 1 Cell.left) 0 1 z11_11_19_rlb = true := by decide +kernel
def z11_11_19_rrb : Bill := [⟨⟨196938410677,196938410677,196938410677,196938410677,0,0,0,0⟩,⟨591274754976,-1668087115902,913797674033,-1230494259043,881767746469,-1280372782771,1179699960346,-876315343576⟩⟩,⟨⟨196912863334,196912863334,196912863334,196912863334,0,0,0,0⟩,⟨2398985553407,1270983472258,2222850781843,1197026765098,2610756594422,1569083650988,2412786140094,1465348670445⟩⟩,⟨⟨196938410677,196938410677,0,0,196938410677,196938410677,0,0⟩,⟨591274754976,-1668087115902,881767746469,-1280372782771,913797674033,-1230494259043,1179699960346,-876315343576⟩⟩,⟨⟨196912863334,196912863334,0,0,196912863334,196912863334,0,0⟩,⟨2398985553407,1270983472258,2610756594422,1569083650988,2222850781843,1197026765098,2412786140094,1465348670445⟩⟩]
theorem z11_11_19_rr : Q.admits grid (11,11,19) (⟨868,29⟩ : Cfg) (chop (chop cube 0 Cell.right) 1 Cell.right) 0 1 z11_11_19_rrb = true := by decide +kernel
theorem z11_11_20_ : Q.admits grid (11,11,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_21_ : Q.admits grid (11,11,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_22_ : Q.admits grid (11,11,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_23_ : Q.admits grid (11,11,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_11_24_l : Q.admits grid (11,11,24) (⟨1062,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_11_24_rll : Q.admits grid (11,11,24) (⟨1111,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_11_24_rlr : Q.admits grid (11,11,24) (⟨1114,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_11_24_rr : Q.admits grid (11,11,24) (⟨1096,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_12_12_ : Q.admits grid (11,12,12) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_12_13_ : Q.admits grid (11,12,13) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_12_14_ : Q.admits grid (11,12,14) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_12_15_ : Q.admits grid (11,12,15) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
