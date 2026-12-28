import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z12_12_24_l : Q.admits grid (12,12,24) (⟨1064,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rll : Q.admits grid (12,12,24) (⟨1113,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrlll : Q.admits grid (12,12,24) (⟨1179,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrllrll : Q.admits grid (12,12,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrllrlrll : Q.admits grid (12,12,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrllrlrlr : Q.admits grid (12,12,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrllrlrrl : Q.admits grid (12,12,24) (⟨1261,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrllrlrrr : Q.admits grid (12,12,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrllrr : Q.admits grid (12,12,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrlrllll : Q.admits grid (12,12,24) (⟨1241,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrlrlllrl : Q.admits grid (12,12,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrlrlllrr : Q.admits grid (12,12,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrlrllrl : Q.admits grid (12,12,24) (⟨1241,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrlrllrrl : Q.admits grid (12,12,24) (⟨1261,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrlrllrrr : Q.admits grid (12,12,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrlrlr : Q.admits grid (12,12,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z12_12_24_rlrlrrlllb : Bill := [⟨⟨1269906574,1196901437,928559809,851287837,928559809,851287837,587213043,505674237⟩,⟨1634982022489,1603522803644,1395327594964,1369188075543,1395327594964,1369188075543,1160374031818,1139904107068⟩⟩]
theorem z12_12_24_rlrlrrlll : Q.admits grid (12,12,24) (⟨1240,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z12_12_24_rlrlrrlllb = true := by decide +kernel
def z12_12_24_rlrlrrllrllllb : Bill := [⟨⟨1196901437,1160398869,1110498037,1073462114,1024094637,986525360,937691237,899588606⟩,⟨1602634115046,1585973096781,1546340371746,1530331685026,1495161542800,1479806432220,1439457185649,1424777637411⟩⟩]
theorem z12_12_24_rlrlrrllrllll : Q.admits grid (12,12,24) (⟨1325,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 z12_12_24_rlrlrrllrllllb = true := by decide +kernel
def z12_12_24_rlrlrrllrlllrlb : Bill := [⟨⟨1110498037,1073462114,1024094637,986525360,1024094637,986525360,937691237,899588606⟩,⟨1550662971300,1534666739002,1496468539771,1481124918868,1493966995123,1478633842348,1440071210900,1425402159142⟩⟩]
theorem z12_12_24_rlrlrrllrlllrl : Q.admits grid (12,12,24) (⟨1346,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 1 Cell.right) 0 Cell.left) 0 1 z12_12_24_rlrlrrllrlllrlb = true := by decide +kernel
def z12_12_24_rlrlrrllrlllrrb : Bill := [⟨⟨1024094637,986525360,937691237,899588606,937691237,899588606,851287837,812651852⟩,⟨1494400820810,1479070563210,1437833102594,1423166419951,1437833102594,1423166419951,1381572058240,1367580216870⟩⟩]
theorem z12_12_24_rlrlrrllrlllrr : Q.admits grid (12,12,24) (⟨1346,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 1 Cell.right) 0 Cell.right) 0 1 z12_12_24_rlrlrrllrlllrrb = true := by decide +kernel
def z12_12_24_rlrlrrllrllrb : Bill := [⟨⟨1160398869,1123896300,986525360,948956083,986525360,948956083,812651852,774015866⟩,⟨1585038006201,1567786144691,1475951697005,1459985538121,1475951697005,1459985538121,1368098528647,1353464346310⟩⟩]
theorem z12_12_24_rlrlrrllrllr : Q.admits grid (12,12,24) (⟨1304,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 z12_12_24_rlrlrrllrllrb = true := by decide +kernel
theorem z12_12_24_rlrlrrllrlr : Q.admits grid (12,12,24) (⟨1283,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
def z12_12_24_rlrlrrllrrb : Bill := [⟨⟨1024094637,948956083,678481037,599075649,851287837,774015866,505674237,424135431⟩,⟨1505139387385,1473992396061,1236486112894,1210675419123,1405248198568,1376684575984,1139142787596,1116088887273⟩⟩]
theorem z12_12_24_rlrlrrllrr : Q.admits grid (12,12,24) (⟨1262,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.right) 0 1 z12_12_24_rlrlrrllrrb = true := by decide +kernel
theorem z12_12_24_rlrlrrlr : Q.admits grid (12,12,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrlrrr : Q.admits grid (12,12,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rlrr : Q.admits grid (12,12,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_12_24_rr : Q.admits grid (12,12,24) (⟨1098,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_13_13_ : Q.admits grid (12,13,13) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_14_ : Q.admits grid (12,13,14) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_15_ : Q.admits grid (12,13,15) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_16_ : Q.admits grid (12,13,16) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_17_ : Q.admits grid (12,13,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_18_ : Q.admits grid (12,13,18) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_19_ : Q.admits grid (12,13,19) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_20_ : Q.admits grid (12,13,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_21_ : Q.admits grid (12,13,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_22_l : Q.admits grid (12,13,22) (⟨845,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_13_22_r : Q.admits grid (12,13,22) (⟨846,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_13_23_ : Q.admits grid (12,13,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_13_24_l : Q.admits grid (12,13,24) (⟨1064,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_13_24_rll : Q.admits grid (12,13,24) (⟨1113,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_13_24_rlrllllll : Q.admits grid (12,13,24) (⟨1241,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.left) 2 Cell.left) 1 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
def z12_13_24_rlrlllllrb : Bill := [⟨⟨1103515565,953345516,959006734,805223964,930104968,775599654,785596137,627478102⟩,⟨1642805308715,1588192350612,1624041676958,1573695127344,1443398835575,1393801641093,1425566451243,1380376739653⟩⟩]
theorem z12_13_24_rlrlllllr : Q.admits grid (12,13,24) (⟨1241,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.left) 2 Cell.left) 1 Cell.left) 0 Cell.right) 0 1 z12_13_24_rlrlllllrb = true := by decide +kernel
theorem z12_13_24_rlrllllr : Q.admits grid (12,13,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
def z12_13_24_rlrlllrlb : Bill := [⟨⟨1131091378,985256594,982969826,833522321,775599654,621094340,627478102,469360067⟩,⟨1771595034830,1702235141738,1756888042635,1691496758562,1393443876936,1333766830565,1380820817744,1325413495163⟩⟩]
theorem z12_13_24_rlrlllrl : Q.admits grid (12,13,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 z12_13_24_rlrlllrlb = true := by decide +kernel
theorem z12_13_24_rlrlllrr : Q.admits grid (12,13,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_13_24_rlrllr : Q.admits grid (12,13,24) (⟨1179,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_13_24_rlrlrlll : Q.admits grid (12,13,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_13_24_rlrlrllr : Q.admits grid (12,13,24) (⟨1220,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_13_24_rlrlrlr : Q.admits grid (12,13,24) (⟨1199,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_13_24_rlrlrr : Q.admits grid (12,13,24) (⟨1179,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_13_24_rlrr : Q.admits grid (12,13,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_13_24_rr : Q.admits grid (12,13,24) (⟨1098,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_14_14_ : Q.admits grid (12,14,14) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_15_ : Q.admits grid (12,14,15) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_16_ : Q.admits grid (12,14,16) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_17_ : Q.admits grid (12,14,17) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_18_ : Q.admits grid (12,14,18) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_19_ : Q.admits grid (12,14,19) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_20_ : Q.admits grid (12,14,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_21_ : Q.admits grid (12,14,21) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_22_ : Q.admits grid (12,14,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_23_ : Q.admits grid (12,14,23) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_14_24_l : Q.admits grid (12,14,24) (⟨1064,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_14_24_rll : Q.admits grid (12,14,24) (⟨1114,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z12_14_24_rlr : Q.admits grid (12,14,24) (⟨1116,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_14_24_rr : Q.admits grid (12,14,24) (⟨1099,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z12_15_15_ : Q.admits grid (12,15,15) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_15_16_ : Q.admits grid (12,15,16) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_15_17_ : Q.admits grid (12,15,17) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_15_18_ : Q.admits grid (12,15,18) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_15_19_ : Q.admits grid (12,15,19) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_15_20_ : Q.admits grid (12,15,20) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_15_21_ : Q.admits grid (12,15,21) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_15_22_ : Q.admits grid (12,15,22) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z12_15_23_ : Q.admits grid (12,15,23) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
