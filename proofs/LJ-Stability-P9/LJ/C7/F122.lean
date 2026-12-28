import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z12_15_24_l : Q.admits grid (12,15,24) (⟨1066,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_15_24_rll : Q.admits grid (12,15,24) (⟨1116,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_15_24_rlr : Q.admits grid (12,15,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_15_24_rr : Q.admits grid (12,15,24) (⟨1101,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_16_16_ : Q.admits grid (12,16,16) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z12_16_17_lb : Bill := [⟨⟨0,197723233858,0,197723233858,0,197723233858,0,197723233858⟩,⟨4846021316233,5211388757033,3451973658229,3852702094169,4057169382313,4433729385335,2753153017285,3157822425461⟩⟩]
theorem z12_16_17_l : Q.admits grid (12,16,17) (⟨839,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 z12_16_17_lb = true := by decide +kernel
def z12_16_17_rb : Bill := [⟨⟨197723233858,0,197723233858,0,197723233858,0,197723233858,0⟩,⟨5235117896881,5597185729702,3854032535731,4251171557908,4443409341109,4818603113059,3146324467183,3549685636599⟩⟩]
theorem z12_16_17_r : Q.admits grid (12,16,17) (⟨840,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z12_16_17_rb = true := by decide +kernel
theorem z12_16_18_ : Q.admits grid (12,16,18) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_16_19_ : Q.admits grid (12,16,19) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_16_20_ : Q.admits grid (12,16,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_16_21_ : Q.admits grid (12,16,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_16_22_ : Q.admits grid (12,16,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_16_23_ : Q.admits grid (12,16,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_16_24_l : Q.admits grid (12,16,24) (⟨1069,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_16_24_rll : Q.admits grid (12,16,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_16_24_rlrll : Q.admits grid (12,16,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_16_24_rlrlr : Q.admits grid (12,16,24) (⟨1163,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_16_24_rlrr : Q.admits grid (12,16,24) (⟨1143,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_16_24_rr : Q.admits grid (12,16,24) (⟨1104,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z12_17_17_llb : Bill := [⟨⟨0,0,197723233858,197723233858,0,0,197723233858,197723233858⟩,⟨3430796387084,2416282572678,3791815279204,2802623882542,2806658897302,1853042993464,3171270834457,2238244086221⟩⟩,⟨⟨0,197723233858,0,197723233858,0,197723233858,0,197723233858⟩,⟨3430796387084,3791815279204,2416282572678,2802623882542,2806658897302,3171270834457,1853042993464,2238244086221⟩⟩]
theorem z12_17_17_ll : Q.admits grid (12,17,17) (⟨868,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 2 Cell.left) 0 1 z12_17_17_llb = true := by decide +kernel
def z12_17_17_lrb : Bill := [⟨⟨0,0,197723233858,197723233858,0,0,197723233858,197723233858⟩,⟨2426306882886,1382771224168,2794936578629,1777196915223,1891413154783,907155353957,2258950070363,1295994745900⟩⟩,⟨⟨197723233858,0,197723233858,0,197723233858,0,197723233858,0⟩,⟨3806714472892,4164261106416,2801628727452,3184031572207,3175086372128,3538306003958,2226995273997,2610580978112⟩⟩]
theorem z12_17_17_lr : Q.admits grid (12,17,17) (⟨869,29⟩ : Cfg) (chop (chop cube 1 Cell.left) 2 Cell.right) 0 1 z12_17_17_lrb = true := by decide +kernel
def z12_17_17_rlb : Bill := [⟨⟨197723233858,197723233858,0,0,197723233858,197723233858,0,0⟩,⟨3806714472892,2801628727452,4164261106416,3184031572207,3175086372128,2226995273997,3538306003958,2610580978112⟩⟩,⟨⟨0,197723233858,0,197723233858,0,197723233858,0,197723233858⟩,⟨2426306882886,2794936578629,1382771224168,1777196915223,1891413154783,2258950070363,907155353957,1295994745900⟩⟩]
theorem z12_17_17_rl : Q.admits grid (12,17,17) (⟨869,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.left) 0 1 z12_17_17_rlb = true := by decide +kernel
def z12_17_17_rrb : Bill := [⟨⟨197723233858,197723233858,0,0,197723233858,197723233858,0,0⟩,⟨2799598487045,1764065720749,3164969712626,2154609635582,2253046488157,1273189726013,2619553035514,1660612552152⟩⟩,⟨⟨197723233858,0,197723233858,0,197723233858,0,197723233858,0⟩,⟨2799598487045,3164969712626,1764065720749,2154609635582,2253046488157,2619553035514,1273189726013,1660612552152⟩⟩]
theorem z12_17_17_rr : Q.admits grid (12,17,17) (⟨869,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.right) 0 1 z12_17_17_rrb = true := by decide +kernel
def z12_17_18_lb : Bill := [⟨⟨0,0,197723233858,197723233858,0,0,197723233858,197723233858⟩,⟨1471139512044,-948523384664,1789483297085,-570282371634,1095989831390,-1195976634940,1409755958482,-831669468813⟩⟩]
theorem z12_17_18_l : Q.admits grid (12,17,18) (⟨842,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 z12_17_18_lb = true := by decide +kernel
def z12_17_18_rb : Bill := [⟨⟨197723233858,197723233858,0,0,197723233858,197723233858,0,0⟩,⟨1812262387866,-828564406200,2159541924350,-417926762322,1381578962913,-1127486349903,1726056489613,-729310713047⟩⟩]
theorem z12_17_18_r : Q.admits grid (12,17,18) (⟨842,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 z12_17_18_rb = true := by decide +kernel
theorem z12_17_19_ : Q.admits grid (12,17,19) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_17_20_ : Q.admits grid (12,17,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_17_21_ : Q.admits grid (12,17,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_17_22_l : Q.admits grid (12,17,22) (⟨849,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_22_rl : Q.admits grid (12,17,22) (⟨877,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_22_rr : Q.admits grid (12,17,22) (⟨878,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_17_23_l : Q.admits grid (12,17,23) (⟨852,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_23_rl : Q.admits grid (12,17,23) (⟨880,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_23_rr : Q.admits grid (12,17,23) (⟨881,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_17_24_ll : Q.admits grid (12,17,24) (⟨1089,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_24_lrl : Q.admits grid (12,17,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_24_lrrl : Q.admits grid (12,17,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_24_lrrrl : Q.admits grid (12,17,24) (⟨1160,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_24_lrrrr : Q.admits grid (12,17,24) (⟨1161,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_17_24_rll : Q.admits grid (12,17,24) (⟨1121,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_24_rlrl : Q.admits grid (12,17,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_24_rlrrll : Q.admits grid (12,17,24) (⟨1187,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_17_24_rlrrlr : Q.admits grid (12,17,24) (⟨1187,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_17_24_rlrrr : Q.admits grid (12,17,24) (⟨1166,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_17_24_rr : Q.admits grid (12,17,24) (⟨1106,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_18_18_ : Q.admits grid (12,18,18) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_18_19_ : Q.admits grid (12,18,19) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_18_20_ : Q.admits grid (12,18,20) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_18_21_ : Q.admits grid (12,18,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_18_22_ : Q.admits grid (12,18,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_18_23_ : Q.admits grid (12,18,23) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_18_24_ll : Q.admits grid (12,18,24) (⟨1090,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_lrl : Q.admits grid (12,18,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_lrrl : Q.admits grid (12,18,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_lrrrl : Q.admits grid (12,18,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_lrrrr : Q.admits grid (12,18,24) (⟨1163,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rl : Q.admits grid (12,18,24) (⟨1103,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrll : Q.admits grid (12,18,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrlr : Q.admits grid (12,18,24) (⟨1149,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrrl : Q.admits grid (12,18,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrrrl : Q.admits grid (12,18,24) (⟨1172,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrrrrll : Q.admits grid (12,18,24) (⟨1214,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrrrrlrl : Q.admits grid (12,18,24) (⟨1236,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrrrrlrrl : Q.admits grid (12,18,24) (⟨1257,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
def z12_18_24_rrrrrlrrrb : Bill := [⟨⟨2886470,38307642,34937793,71392878,25510933,61661926,57562256,94747163⟩,⟨80726584937225,92157698476357,79413942880517,91178720823957,81182100171172,92848741525110,79869458114464,91869763872710⟩⟩,⟨⟨385988249,266773850,278115499,155421334,309842779,188172074,201970029,76819557⟩,⟨12966306407027,17767374093462,13813745374040,18754952110285,11240785638277,16140775006931,12088224605290,17128353023753⟩⟩]
theorem z12_18_24_rrrrrlrrr : Q.admits grid (12,18,24) (⟨1256,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.right) 0 1 z12_18_24_rrrrrlrrrb = true := by decide +kernel
theorem z12_18_24_rrrrrrl : Q.admits grid (12,18,24) (⟨1213,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrrrrrrl : Q.admits grid (12,18,24) (⟨1235,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrrrrrrrll : Q.admits grid (12,18,24) (⟨1277,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z12_18_24_rrrrrrrrlrb : Bill := [⟨⟨43586430,61408220,75697583,94029074,66253126,84434705,98364280,117055560⟩,⟨87015420848141,92848741525110,85869610993587,91869763872710,87588699989491,93539784573863,86442890134937,92560806921463⟩⟩]
theorem z12_18_24_rrrrrrrrlr : Q.admits grid (12,18,24) (⟨1277,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 z12_18_24_rrrrrrrrlrb = true := by decide +kernel
theorem z12_18_24_rrrrrrrrrl : Q.admits grid (12,18,24) (⟨1276,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_18_24_rrrrrrrrrrl : Q.admits grid (12,18,24) (⟨1298,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z12_18_24_rrrrrrrrrrrlb : Bill := [⟨⟨82859943,91950284,90776371,99992369,88448010,97627050,96364437,105669135⟩,⟨87015795062214,93050295747663,86442890134937,92560806921463,87302434632889,93395817272039,86729529705612,92906328445839⟩⟩]
theorem z12_18_24_rrrrrrrrrrrl : Q.admits grid (12,18,24) (⟨1319,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 0 1 z12_18_24_rrrrrrrrrrrlb = true := by decide +kernel
def z12_18_24_rrrrrrrrrrrrb : Bill := [⟨⟨94354630,94325799,94329765,94300540,94337078,94307969,94312214,94282710⟩,⟨87302434632889,93395817272039,86729529705612,92906328445839,87589074203564,93741338796416,87016169276287,93251849970216⟩⟩]
theorem z12_18_24_rrrrrrrrrrrr : Q.admits grid (12,18,24) (⟨1318,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 0 1 z12_18_24_rrrrrrrrrrrrb = true := by decide +kernel
theorem z12_19_19_ : Q.admits grid (12,19,19) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
