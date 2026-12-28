import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z11_12_16_ : Q.admits grid (11,12,16) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z11_12_17_lb : Bill := [⟨⟨0,0,0,0,196938410677,196938410677,196938410677,196938410677⟩,⟨5443568604463,3268980999274,5476216327299,3567629915175,5703951620230,3620380928164,5716534041676,3878622605207⟩⟩,⟨⟨0,0,0,0,196912863334,196912863334,196912863334,196912863334⟩,⟨3195390854427,2835420377782,2469109634042,2245847298576,3277413367204,2964219947705,2540819824443,2353880049934⟩⟩]
theorem z11_12_17_l : Q.admits grid (11,12,17) (⟨836,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 z11_12_17_lb = true := by decide +kernel
def z11_12_17_rb : Bill := [⟨⟨196938410677,196938410677,196938410677,196938410677,0,0,0,0⟩,⟨5717830786479,3619234608491,5729643366277,3878343725283,5966565043296,3952137937328,5962975288415,4177544175510⟩⟩,⟨⟨196912863334,196912863334,196912863334,196912863334,0,0,0,0⟩,⟨3281687217323,2967006746290,2541752201782,2353820562072,3357122281289,3085581644083,2609292986499,2455121459477⟩⟩]
theorem z11_12_17_r : Q.admits grid (11,12,17) (⟨836,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z11_12_17_rb = true := by decide +kernel
def z11_12_18_lb : Bill := [⟨⟨0,0,0,0,196938410677,196938410677,196938410677,196938410677⟩,⟨3268980999274,-195183743092,3567629915175,452938502410,3620380928164,302215481701,3878622605207,883066076807⟩⟩,⟨⟨0,0,0,0,196912863334,196912863334,196912863334,196912863334⟩,⟨2835420377782,2022098840962,2245847298576,1612133412124,2964219947705,2225933008010,2353880049934,1781394116649⟩⟩]
theorem z11_12_18_l : Q.admits grid (11,12,18) (⟨838,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 z11_12_18_lb = true := by decide +kernel
def z11_12_18_rb : Bill := [⟨⟨196938410677,196938410677,196938410677,196938410677,0,0,0,0⟩,⟨3619234608491,277500521845,3878343725283,861368695838,3952137937328,743782120101,4177544175510,1269929237968⟩⟩,⟨⟨196912863334,196912863334,196912863334,196912863334,0,0,0,0⟩,⟨2967006746290,2225493978607,2353820562072,1778759098003,3085581644083,2412430285656,2455121459477,1936111179993⟩⟩]
theorem z11_12_18_r : Q.admits grid (11,12,18) (⟨838,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z11_12_18_rb = true := by decide +kernel
theorem z11_12_19_ : Q.admits grid (11,12,19) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_12_20_ : Q.admits grid (11,12,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_12_21_ : Q.admits grid (11,12,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_12_22_ : Q.admits grid (11,12,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_12_23_ : Q.admits grid (11,12,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_12_24_l : Q.admits grid (11,12,24) (⟨1063,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_12_24_rll : Q.admits grid (11,12,24) (⟨1112,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_12_24_rlr : Q.admits grid (11,12,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_12_24_rr : Q.admits grid (11,12,24) (⟨1097,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_13_13_ : Q.admits grid (11,13,13) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_13_14_ : Q.admits grid (11,13,14) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_13_15_ : Q.admits grid (11,13,15) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_13_16_ : Q.admits grid (11,13,16) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z11_13_17_lb : Bill := [⟨⟨0,0,0,0,196938410677,196938410677,196938410677,196938410677⟩,⟨5476216327299,3567629915175,5385094470558,3587982439097,5716534041676,3878622605207,5620968270704,3886189101638⟩⟩,⟨⟨0,0,0,0,196912863334,196912863334,196912863334,196912863334⟩,⟨2469109634042,2245847298576,2102739420569,1936768013741,2540819824443,2353880049934,2172165714244,2038229538740⟩⟩]
theorem z11_13_17_l : Q.admits grid (11,13,17) (⟨836,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 z11_13_17_lb = true := by decide +kernel
def z11_13_17_rb : Bill := [⟨⟨196938410677,196938410677,196938410677,196938410677,0,0,0,0⟩,⟨5729643366277,3878343725283,5633073545528,3885593532738,5962975288415,4177544175510,5863434301178,4174310448128⟩⟩,⟨⟨196912863334,196912863334,196912863334,196912863334,0,0,0,0⟩,⟨2541752201782,2353820562072,2171457610151,2036737457764,2609292986499,2455121459477,2237475559633,2132665146936⟩⟩]
theorem z11_13_17_r : Q.admits grid (11,13,17) (⟨836,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z11_13_17_rb = true := by decide +kernel
def z11_13_18_lb : Bill := [⟨⟨0,0,0,0,196938410677,196938410677,196938410677,196938410677⟩,⟨3567629915175,452938502410,3587982439097,618439103376,3878622605207,883066076807,3886189101638,1024899184111⟩⟩,⟨⟨0,0,0,0,196912863334,196912863334,196912863334,196912863334⟩,⟨2245847298576,1612133412124,1936768013741,1377651250632,2353880049934,1781394116649,2038229538740,1534748329018⟩⟩]
theorem z11_13_18_l : Q.admits grid (11,13,18) (⟨838,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 z11_13_18_lb = true := by decide +kernel
def z11_13_18_rb : Bill := [⟨⟨196938410677,196938410677,196938410677,196938410677,0,0,0,0⟩,⟨3878343725283,861368695838,3885593532738,1003779980609,4177544175510,1269929237968,4174310448128,1392108123871⟩⟩,⟨⟨196912863334,196912863334,196912863334,196912863334,0,0,0,0⟩,⟨2353820562072,1778759098003,2036737457764,1530951364463,2455121459477,1936111179993,2132665146936,1677933576569⟩⟩]
theorem z11_13_18_r : Q.admits grid (11,13,18) (⟨838,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 z11_13_18_rb = true := by decide +kernel
theorem z11_13_19_ : Q.admits grid (11,13,19) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_13_20_ : Q.admits grid (11,13,20) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_13_21_ : Q.admits grid (11,13,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_13_22_ : Q.admits grid (11,13,22) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_13_23_ : Q.admits grid (11,13,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_13_24_l : Q.admits grid (11,13,24) (⟨1062,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_13_24_rll : Q.admits grid (11,13,24) (⟨1112,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_13_24_rlr : Q.admits grid (11,13,24) (⟨1114,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_13_24_rr : Q.admits grid (11,13,24) (⟨1097,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_14_14_ : Q.admits grid (11,14,14) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_15_ : Q.admits grid (11,14,15) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_16_ : Q.admits grid (11,14,16) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_17_ : Q.admits grid (11,14,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_18_ : Q.admits grid (11,14,18) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_19_ : Q.admits grid (11,14,19) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_20_ : Q.admits grid (11,14,20) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_21_ : Q.admits grid (11,14,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_22_ : Q.admits grid (11,14,22) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_23_ : Q.admits grid (11,14,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_14_24_l : Q.admits grid (11,14,24) (⟨1063,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_14_24_rll : Q.admits grid (11,14,24) (⟨1112,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_14_24_rlr : Q.admits grid (11,14,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_14_24_rr : Q.admits grid (11,14,24) (⟨1097,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_15_15_ : Q.admits grid (11,15,15) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_15_16_ : Q.admits grid (11,15,16) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_15_17_ : Q.admits grid (11,15,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_15_18_ : Q.admits grid (11,15,18) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_15_19_ : Q.admits grid (11,15,19) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_15_20_ : Q.admits grid (11,15,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_15_21_ : Q.admits grid (11,15,21) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_15_22_ : Q.admits grid (11,15,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_15_23_ : Q.admits grid (11,15,23) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_15_24_l : Q.admits grid (11,15,24) (⟨1065,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_15_24_rll : Q.admits grid (11,15,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_15_24_rlr : Q.admits grid (11,15,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_15_24_rr : Q.admits grid (11,15,24) (⟨1099,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_16_16_ : Q.admits grid (11,16,16) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z11_16_17_lb : Bill := [⟨⟨0,197723233858,0,197723233858,0,197723233858,0,197723233858⟩,⟨5440987498113,5798835672796,3939067062885,4341602679228,4846021316233,5211388757033,3451973658229,3852702094169⟩⟩]
theorem z11_16_17_l : Q.admits grid (11,16,17) (⟨839,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 z11_16_17_lb = true := by decide +kernel
def z11_16_17_rb : Bill := [⟨⟨197723233858,0,197723233858,0,197723233858,0,197723233858,0⟩,⟨5834289705842,6185578804301,4353204713210,4748470233462,5235117896881,5597185729702,3854032535731,4251171557908⟩⟩]
theorem z11_16_17_r : Q.admits grid (11,16,17) (⟨839,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z11_16_17_rb = true := by decide +kernel
theorem z11_16_18_ : Q.admits grid (11,16,18) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_16_19_ : Q.admits grid (11,16,19) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_16_20_ : Q.admits grid (11,16,20) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_16_21_ : Q.admits grid (11,16,21) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_16_22_ : Q.admits grid (11,16,22) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_16_23_ : Q.admits grid (11,16,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
