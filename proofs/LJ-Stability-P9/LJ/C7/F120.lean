import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
def z11_21_24_lllllb : Bill := [⟨⟨3753065,2059738,3753065,1901566,3753065,1890268,3753065,1732095⟩,⟨1742397763063,2025189359773,90940162978,452729611129,1764311005396,2089155433341,133396146233,536392391234⟩⟩,⟨⟨31328760131,17199319793,31328760131,15879495562,31328760131,15785222403,31328760131,14465398173⟩,⟨5539026588167,5609230147531,5255265185885,5401186081080,4914623724545,5009938993668,4657881405069,4827801253296⟩⟩]
theorem z11_21_24_lllll : Q.admits grid (11,21,24) (⟨1152,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z11_21_24_lllllb = true := by decide +kernel
def z11_21_24_llllrlb : Bill := [⟨⟨2059738,1213075,1901566,975816,1890268,958869,1732095,721609⟩,⟨2033445431701,2170303865054,451603163492,627138097177,2097576145581,2255531292615,535544635706,731816579041⟩⟩,⟨⟨17199319793,10134599623,15879495562,8154863278,15785222403,8013453539,14465398173,6033717193⟩,⟨5621005312442,5649637162767,5409486181994,5474949249650,5013522493764,5054781316375,4828137092787,4905752622480⟩⟩]
theorem z11_21_24_llllrl : Q.admits grid (11,21,24) (⟨1174,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z11_21_24_llllrlb = true := by decide +kernel
def z11_21_24_llllrrlb : Bill := [⟨⟨1213075,789743,975816,512941,958869,493169,721609,216367⟩,⟨2207638345178,2276416045438,626116186508,714450582427,2294040189740,2373612931338,732437540447,831399907991⟩⟩,⟨⟨10134599623,6602239539,8154863278,4292547136,8013453539,4127569107,6033717193,1817876704⟩,⟨5656476196737,5669173104868,5479898503785,5510785556013,5056769118189,5075801732416,4905984047237,4942990476640⟩⟩]
theorem z11_21_24_llllrrl : Q.admits grid (11,21,24) (⟨1195,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 z11_21_24_llllrrlb = true := by decide +kernel
theorem z11_21_24_llllrrr : Q.admits grid (11,21,24) (⟨1195,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_21_24_lllr : Q.admits grid (11,21,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_21_24_llr : Q.admits grid (11,21,24) (⟨1116,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_21_24_lr : Q.admits grid (11,21,24) (⟨1100,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_21_24_rlll : Q.admits grid (11,21,24) (⟨1145,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_21_24_rllr : Q.admits grid (11,21,24) (⟨1147,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_21_24_rlr : Q.admits grid (11,21,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_21_24_rrl : Q.admits grid (11,21,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_21_24_rrrl : Q.admits grid (11,21,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_21_24_rrrr : Q.admits grid (11,21,24) (⟨1154,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_22_ : Q.admits grid (11,22,22) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_22_23_ : Q.admits grid (11,22,23) (⟨827,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z11_22_24_lllllb : Bill := [⟨⟨3753065,1903595,3753065,1624002,3753065,1728849,3753065,1449257⟩,⟨173331468172,446142702699,-2403969314386,-2009061041308,211463937065,516204898922,-2323310537288,-1898583966461⟩⟩,⟨⟨31328760131,15896425221,31328760131,13563454064,31328760131,14438318248,31328760131,12105347092⟩,⟨5251606149130,5396358144455,4190854069591,4496515380610,4658381331157,4827390657205,3670751318906,3997039452796⟩⟩]
theorem z11_22_24_lllll : Q.admits grid (11,22,24) (⟨1155,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z11_22_24_lllllb = true := by decide +kernel
def z11_22_24_llllrlb : Bill := [⟨⟨1903595,978859,1624002,559471,1728849,716741,1449257,297353⟩,⟨460838477539,622536268723,-2550143157231,-2316217122134,541819896289,723094640066,-2419783594935,-2167443686439⟩⟩,⟨⟨15896425221,8180257765,13563454064,4680801031,14438318248,5993097306,12105347092,2493640572⟩,⟨5407477468219,5472660701717,4493783993387,4636822922460,4828431857008,4905891990007,3985009118927,4138669752995⟩⟩]
theorem z11_22_24_llllrl : Q.admits grid (11,22,24) (⟨1177,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z11_22_24_llllrlb = true := by decide +kernel
def z11_22_24_llllrrllb : Bill := [⟨⟨978859,747675,559471,293338,716741,463714,297353,9377⟩,⟨625500811667,669780605663,-2637868482603,-2573831744053,733396491455,783111738831,-2476571975561,-2407406926177⟩⟩,⟨⟨8180257765,6251215901,4680801031,2460137773,5993097306,3881792071,2493640572,90713942⟩,⟨5479720245305,5495329474699,4635287173539,4670163639007,4906347375349,4925051545022,4131031428780,4168605297430⟩⟩]
theorem z11_22_24_llllrrll : Q.admits grid (11,22,24) (⟨1219,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 z11_22_24_llllrrllb = true := by decide +kernel
theorem z11_22_24_llllrrlrll : Q.admits grid (11,22,24) (⟨1261,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
def z11_22_24_llllrrlrlrlb : Bill := [⟨⟨605695,484642,378526,248736,463714,337201,236546,101295⟩,⟨752187174475,776133987415,-833230167710,-804466529080,783703854562,809046680805,-789103565232,-758976172553⟩⟩,⟨⟨5066503986,4056417211,3170964922,2087972798,3881792071,2826139453,1986253006,857695040⟩,⟨5243977968960,5252441633560,4924509174838,4937499338950,4925078717697,4934324509996,4621597313560,4635328705729⟩⟩]
theorem z11_22_24_llllrrlrlrl : Q.admits grid (11,22,24) (⟨1282,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 z11_22_24_llllrrlrlrlb = true := by decide +kernel
theorem z11_22_24_llllrrlrlrr : Q.admits grid (11,22,24) (⟨1282,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_llllrrlrr : Q.admits grid (11,22,24) (⟨1241,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_llllrrr : Q.admits grid (11,22,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_lllr : Q.admits grid (11,22,24) (⟨1137,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_llrl : Q.admits grid (11,22,24) (⟨1139,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_22_24_llrr : Q.admits grid (11,22,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_lrl : Q.admits grid (11,22,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_22_24_lrr : Q.admits grid (11,22,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rlll : Q.admits grid (11,22,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rllr : Q.admits grid (11,22,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rlr : Q.admits grid (11,22,24) (⟨1131,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rrll : Q.admits grid (11,22,24) (⟨1153,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rrlrl : Q.admits grid (11,22,24) (⟨1175,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rrlrrll : Q.admits grid (11,22,24) (⟨1218,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rrlrrlr : Q.admits grid (11,22,24) (⟨1218,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rrlrrrl : Q.admits grid (11,22,24) (⟨1218,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rrlrrrr : Q.admits grid (11,22,24) (⟨1218,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_22_24_rrr : Q.admits grid (11,22,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_23_23_l : Q.admits grid (11,23,23) (⟨857,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
def z11_23_23_rb : Bill := [⟨⟨479033029,479033029,31328760131,31328760131,479033029,479033029,31328760131,31328760131⟩,⟨3657951175910,1966350771976,4033740057918,2530495970549,3289409542117,1707566916659,3654641560396,2242089840150⟩⟩]
theorem z11_23_23_r : Q.admits grid (11,23,23) (⟨857,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 z11_23_23_rb = true := by decide +kernel
theorem z11_23_24_llll : Q.admits grid (11,23,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_23_24_lllrl : Q.admits grid (11,23,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_23_24_lllrr : Q.admits grid (11,23,24) (⟨1164,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_23_24_llrl : Q.admits grid (11,23,24) (⟨1146,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_23_24_llrr : Q.admits grid (11,23,24) (⟨1149,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_23_24_lrl : Q.admits grid (11,23,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_23_24_lrrl : Q.admits grid (11,23,24) (⟨1157,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_23_24_lrrr : Q.admits grid (11,23,24) (⟨1159,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_23_24_rll : Q.admits grid (11,23,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_23_24_rlr : Q.admits grid (11,23,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_23_24_rrl : Q.admits grid (11,23,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_23_24_rrrl : Q.admits grid (11,23,24) (⟨1156,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_23_24_rrrr : Q.admits grid (11,23,24) (⟨1159,22⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_12_ : Q.admits grid (12,12,12) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_13_ : Q.admits grid (12,12,13) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_14_ : Q.admits grid (12,12,14) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_15_ : Q.admits grid (12,12,15) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_16_ : Q.admits grid (12,12,16) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_17_ : Q.admits grid (12,12,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_18_ : Q.admits grid (12,12,18) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_19_ : Q.admits grid (12,12,19) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_20_ : Q.admits grid (12,12,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_21_ : Q.admits grid (12,12,21) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_12_22_l : Q.admits grid (12,12,22) (⟨845,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_22_r : Q.admits grid (12,12,22) (⟨847,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_23_ : Q.admits grid (12,12,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
