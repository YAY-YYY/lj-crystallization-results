import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z2_5_20_ : Q.admits grid (2,5,20) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_21_ : Q.admits grid (2,5,21) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_5_22_llll : Q.admits grid (2,5,22) (⟨923,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 1 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_5_22_lllr : Q.admits grid (2,5,22) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 1 Cell.left) 1 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_5_22_llrl : Q.admits grid (2,5,22) (⟨924,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 1 Cell.left) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_5_22_llrr : Q.admits grid (2,5,22) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 1 Cell.left) 1 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_5_22_lrl : Q.admits grid (2,5,22) (⟨896,29⟩ : Cfg) (chop (chop (chop cube 1 Cell.left) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_5_22_lrrl : Q.admits grid (2,5,22) (⟨962,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 1 Cell.right) 2 Cell.right) 2 Cell.left) 37094601587877435068515625702285004054446002993000625462874749250435309514012313620896051206948399210694130601411213811705765384011538915695665914916992187500000000000000000000000000000000000000000000000000 90363025031 [] = true := by decide +kernel
theorem z2_5_22_lrrr : Q.admits grid (2,5,22) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.left) 1 Cell.right) 2 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_5_22_rl : Q.admits grid (2,5,22) (⟨868,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_5_22_rrll : Q.admits grid (2,5,22) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z2_5_22_rrlrl : Q.admits grid (2,5,22) (⟨953,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_5_22_rrlrr : Q.admits grid (2,5,22) (⟨64,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_5_22_rrr : Q.admits grid (2,5,22) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 2 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_5_23_ : Q.admits grid (2,5,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_5_24_ : Q.admits grid (2,5,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_6_6_ : Q.admits grid (2,6,6) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_7_ : Q.admits grid (2,6,7) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_8_ : Q.admits grid (2,6,8) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_9_ : Q.admits grid (2,6,9) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_10_ : Q.admits grid (2,6,10) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_11_ : Q.admits grid (2,6,11) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_12_ : Q.admits grid (2,6,12) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_13_ : Q.admits grid (2,6,13) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_14_ : Q.admits grid (2,6,14) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_15_ : Q.admits grid (2,6,15) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_16_ : Q.admits grid (2,6,16) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_17_ : Q.admits grid (2,6,17) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_18_ : Q.admits grid (2,6,18) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_19_ : Q.admits grid (2,6,19) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_20_ : Q.admits grid (2,6,20) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_21_ : Q.admits grid (2,6,21) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_6_22_l : Q.admits grid (2,6,22) (⟨840,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_6_22_rll : Q.admits grid (2,6,22) (⟨897,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_6_22_rlrl : Q.admits grid (2,6,22) (⟨925,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_6_22_rlrr : Q.admits grid (2,6,22) (⟨961,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.right) 4052898714429854244197575105832108969803129809069325870962150967831609156721591191078316347710660700691574536676265345351080243876080203335732221603393554687500000000000000000000000000000000000000000000000 29749636603 [] = true := by decide +kernel
theorem z2_6_22_rr : Q.admits grid (2,6,22) (⟨58,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z2_6_23_ : Q.admits grid (2,6,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_6_24_ : Q.admits grid (2,6,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_7_7_ : Q.admits grid (2,7,7) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_8_ : Q.admits grid (2,7,8) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_9_ : Q.admits grid (2,7,9) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_10_ : Q.admits grid (2,7,10) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_11_ : Q.admits grid (2,7,11) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_12_ : Q.admits grid (2,7,12) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_13_ : Q.admits grid (2,7,13) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_14_ : Q.admits grid (2,7,14) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_15_ : Q.admits grid (2,7,15) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_16_ : Q.admits grid (2,7,16) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_17_ : Q.admits grid (2,7,17) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_18_ : Q.admits grid (2,7,18) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_19_ : Q.admits grid (2,7,19) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_20_ : Q.admits grid (2,7,20) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_21_ : Q.admits grid (2,7,21) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_7_22_l : Q.admits grid (2,7,22) (⟨840,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_7_22_rl : Q.admits grid (2,7,22) (⟨869,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_7_22_rrl : Q.admits grid (2,7,22) (⟨898,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_7_22_rrrl : Q.admits grid (2,7,22) (⟨926,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z2_7_22_rrrr : Q.admits grid (2,7,22) (⟨954,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 0 Cell.right) 2 Cell.right) 89159532007093910463315128638912948446542026651946900504447369660475877919742632527868465805894307206222621569339099145201480026864187365471359405517578125000000000000000000000000000000000000000000000000 160008517 [] = true := by decide +kernel
theorem z2_7_23_ : Q.admits grid (2,7,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_7_24_ : Q.admits grid (2,7,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z2_8_8_ : Q.admits grid (2,8,8) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_9_ : Q.admits grid (2,8,9) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_10_ : Q.admits grid (2,8,10) (⟨789,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_11_ : Q.admits grid (2,8,11) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_12_ : Q.admits grid (2,8,12) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_13_ : Q.admits grid (2,8,13) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_14_ : Q.admits grid (2,8,14) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_15_ : Q.admits grid (2,8,15) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_16_ : Q.admits grid (2,8,16) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_17_ : Q.admits grid (2,8,17) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_18_ : Q.admits grid (2,8,18) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_19_ : Q.admits grid (2,8,19) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_20_ : Q.admits grid (2,8,20) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_21_ : Q.admits grid (2,8,21) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z2_8_22_ : Q.admits grid (2,8,22) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
