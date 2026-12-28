import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z10_14_21_ : Q.admits grid (10,14,21) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_14_22_ : Q.admits grid (10,14,22) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_14_23_ : Q.admits grid (10,14,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_14_24_l : Q.admits grid (10,14,24) (⟨1061,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_14_24_rll : Q.admits grid (10,14,24) (⟨1110,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_14_24_rlr : Q.admits grid (10,14,24) (⟨1113,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_14_24_rr : Q.admits grid (10,14,24) (⟨1095,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_15_15_ : Q.admits grid (10,15,15) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_15_16_ : Q.admits grid (10,15,16) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_15_17_ : Q.admits grid (10,15,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_15_18_ : Q.admits grid (10,15,18) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_15_19_ : Q.admits grid (10,15,19) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_15_20_ : Q.admits grid (10,15,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_15_21_ : Q.admits grid (10,15,21) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_15_22_ : Q.admits grid (10,15,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_15_23_ : Q.admits grid (10,15,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_15_24_l : Q.admits grid (10,15,24) (⟨1063,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_15_24_rll : Q.admits grid (10,15,24) (⟨1113,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_15_24_rlr : Q.admits grid (10,15,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_15_24_rr : Q.admits grid (10,15,24) (⟨1098,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_16_16_ : Q.admits grid (10,16,16) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_16_17_ : Q.admits grid (10,16,17) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_16_18_ : Q.admits grid (10,16,18) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_16_19_ : Q.admits grid (10,16,19) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_16_20_ : Q.admits grid (10,16,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_16_21_ : Q.admits grid (10,16,21) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_16_22_ : Q.admits grid (10,16,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_16_23_ : Q.admits grid (10,16,23) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_16_24_l : Q.admits grid (10,16,24) (⟨1066,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_16_24_rll : Q.admits grid (10,16,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_16_24_rlr : Q.admits grid (10,16,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_16_24_rr : Q.admits grid (10,16,24) (⟨1100,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z10_17_17_lb : Bill := [⟨⟨0,0,197723233858,197723233858,0,0,197723233858,197723233858⟩,⟨3955819824141,1465970483944,4340664210787,1930713666523,3897580775668,1557565310862,4274343882491,2000972715081⟩⟩]
theorem z10_17_17_l : Q.admits grid (10,17,17) (⟨839,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 z10_17_17_lb = true := by decide +kernel
def z10_17_17_rlb : Bill := [⟨⟨197723233858,197723233858,0,0,197723233858,197723233858,0,0⟩,⟨4385698885102,3184208784683,4765595451506,3602723274755,4312406607061,3180028393318,4688528504795,3588351715011⟩⟩,⟨⟨0,197723233858,0,197723233858,0,197723233858,0,197723233858⟩,⟨2753277518146,3176749221045,1467620784842,1931791111795,2768926325922,3177696274597,1559289045027,2002147477702⟩⟩]
theorem z10_17_17_rl : Q.admits grid (10,17,17) (⟨868,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.left) 0 1 z10_17_17_rlb = true := by decide +kernel
def z10_17_17_rrb : Bill := [⟨⟨197723233858,197723233858,0,0,197723233858,197723233858,0,0⟩,⟨3171122466722,1943249464371,3569702639605,2380071653244,3174021360535,2014670601238,3562845547673,2435641045142⟩⟩,⟨⟨197723233858,0,197723233858,0,197723233858,0,197723233858,0⟩,⟨3171122466722,3569702639605,1943249464371,2380071653244,3174021360535,3562845547673,2014670601238,2435641045142⟩⟩]
theorem z10_17_17_rr : Q.admits grid (10,17,17) (⟨868,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.right) 0 1 z10_17_17_rrb = true := by decide +kernel
def z10_17_18_lb : Bill := [⟨⟨0,0,197723233858,197723233858,0,0,197723233858,197723233858⟩,⟨1576337402816,-1629816672235,1983015668874,-1124029461531,1672308308737,-1352204827676,2060111450220,-880382891805⟩⟩]
theorem z10_17_18_l : Q.admits grid (10,17,18) (⟨841,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 z10_17_18_lb = true := by decide +kernel
def z10_17_18_rb : Bill := [⟨⟨197723233858,197723233858,0,0,197723233858,197723233858,0,0⟩,⟨1981306931891,-1218542897941,2381228796616,-722492702071,2057441865561,-971139722497,2442739899018,-504093307730⟩⟩]
theorem z10_17_18_r : Q.admits grid (10,17,18) (⟨841,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 z10_17_18_rb = true := by decide +kernel
theorem z10_17_19_ : Q.admits grid (10,17,19) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_17_20_ : Q.admits grid (10,17,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_17_21_ : Q.admits grid (10,17,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_17_22_ : Q.admits grid (10,17,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_17_23_ : Q.admits grid (10,17,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_17_24_ll : Q.admits grid (10,17,24) (⟨1085,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_17_24_lr : Q.admits grid (10,17,24) (⟨1092,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_17_24_rll : Q.admits grid (10,17,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_17_24_rlrl : Q.admits grid (10,17,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_17_24_rlrr : Q.admits grid (10,17,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_17_24_rr : Q.admits grid (10,17,24) (⟨1102,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_18_18_ : Q.admits grid (10,18,18) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_18_19_ : Q.admits grid (10,18,19) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_18_20_ : Q.admits grid (10,18,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_18_21_ : Q.admits grid (10,18,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_18_22_ : Q.admits grid (10,18,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_18_23_ : Q.admits grid (10,18,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_18_24_ll : Q.admits grid (10,18,24) (⟨1087,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_18_24_lrl : Q.admits grid (10,18,24) (⟨1113,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_18_24_lrr : Q.admits grid (10,18,24) (⟨1116,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_18_24_rl : Q.admits grid (10,18,24) (⟨1099,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_18_24_rrl : Q.admits grid (10,18,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_18_24_rrr : Q.admits grid (10,18,24) (⟨1126,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_19_19_ : Q.admits grid (10,19,19) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_19_20_ : Q.admits grid (10,19,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_19_21_ : Q.admits grid (10,19,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_19_22_ : Q.admits grid (10,19,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_19_23_ : Q.admits grid (10,19,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_19_24_ll : Q.admits grid (10,19,24) (⟨1088,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_19_24_lrl : Q.admits grid (10,19,24) (⟨1114,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_19_24_lrr : Q.admits grid (10,19,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_19_24_rl : Q.admits grid (10,19,24) (⟨1100,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_19_24_rrl : Q.admits grid (10,19,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z10_19_24_rrr : Q.admits grid (10,19,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z10_20_20_ : Q.admits grid (10,20,20) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_20_21_ : Q.admits grid (10,20,21) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_20_22_ : Q.admits grid (10,20,22) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z10_20_23_ : Q.admits grid (10,20,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
