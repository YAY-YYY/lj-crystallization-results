import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z4_6_20_l : Q.admits grid (4,6,20) (⟨836,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
def z4_6_20_rlb : Bill := [⟨⟨167229974,11772990205,167229974,11772990205,167229974,11772990205,167229974,11772990205⟩,⟨36281955897245,40017032811843,30759811519623,34494888434221,26392936119205,30128013033803,20870791741583,24605868656181⟩⟩,⟨⟨12266294,863547114,12266294,863547114,12266294,863547114,12266294,863547114⟩,⟨28668830107811,29194540723460,27775864990619,28347058222136,27196398375729,27801904499639,26226798704132,26869222957545⟩⟩]
theorem z4_6_20_rl : Q.admits grid (4,6,20) (⟨865,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 z4_6_20_rlb = true := by decide +kernel
def z4_6_20_rrb : Bill := [⟨⟨11772990205,23378750437,11772990205,23378750437,11772990205,23378750437,11772990205,23378750437⟩,⟨40017032811843,43752109726441,34494888434221,38229965348819,30128013033803,33863089948402,24605868656181,28340945570780⟩⟩,⟨⟨863547114,1714827935,863547114,1714827935,863547114,1714827935,863547114,1714827935⟩,⟨29277929899894,29818942100370,28354949043479,28946130194905,27751241415348,28380160914136,26742278081135,27411429087345⟩⟩]
theorem z4_6_20_rr : Q.admits grid (4,6,20) (⟨865,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 z4_6_20_rrb = true := by decide +kernel
def z4_6_21_llb : Bill := [⟨⟨23378750437,11574289949,23378750437,11574289949,23378750437,11574289949,23378750437,11574289949⟩,⟨43752109726441,49162051101879,38229965348819,43639906724257,33863089948402,39273031323840,28340945570780,33750886946218⟩⟩,⟨⟨1714827935,848972480,1714827935,848972480,1714827935,848972480,1714827935,848972480⟩,⟨29818942100370,30532436479165,28946130194905,29741359539657,28380160914136,29236555153661,27411429087345,28332249329181⟩⟩]
theorem z4_6_21_ll : Q.admits grid (4,6,21) (⟨866,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 z4_6_21_llb = true := by decide +kernel
theorem z4_6_21_lr : Q.admits grid (4,6,21) (⟨866,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_6_21_r : Q.admits grid (4,6,21) (⟨839,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_6_22_l : Q.admits grid (4,6,22) (⟨841,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_6_22_rl : Q.admits grid (4,6,22) (⟨870,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_6_22_rrll : Q.admits grid (4,6,22) (⟨927,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_6_22_rrlr : Q.admits grid (4,6,22) (⟨926,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_6_22_rrrl : Q.admits grid (4,6,22) (⟨928,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_6_22_rrrr : Q.admits grid (4,6,22) (⟨927,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_6_23_l : Q.admits grid (4,6,23) (⟨844,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_6_23_r : Q.admits grid (4,6,23) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z4_6_24_ : Q.admits grid (4,6,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z4_7_7_ : Q.admits grid (4,7,7) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_8_ : Q.admits grid (4,7,8) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_9_ : Q.admits grid (4,7,9) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_10_ : Q.admits grid (4,7,10) (⟨789,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_11_ : Q.admits grid (4,7,11) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_12_ : Q.admits grid (4,7,12) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_13_ : Q.admits grid (4,7,13) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_14_ : Q.admits grid (4,7,14) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_15_ : Q.admits grid (4,7,15) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_16_ : Q.admits grid (4,7,16) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z4_7_17_lb : Bill := [⟨⟨0,197757388723,0,197757388723,0,197757388723,0,197757388723⟩,⟨16679809428702,18018114693495,15063621460986,16457872775185,15256097183731,16647371241131,13628892641188,15070166755742⟩⟩,⟨⟨0,197723233858,0,197723233858,0,197723233858,0,197723233858⟩,⟨13875312704416,13526015827791,13983139929211,13723264250450,14294349465777,14029715097669,14384568381713,14199851452843⟩⟩,⟨⟨0,101635577908,0,101635577908,0,101635577908,0,101635577908⟩,⟨10309708948972,10574948409592,9505968291172,9828969891158,9620141611972,9940069309082,8805026765337,9176577594023⟩⟩]
theorem z4_7_17_l : Q.admits grid (4,7,17) (⟨828,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 z4_7_17_lb = true := by decide +kernel
def z4_7_17_rb : Bill := [⟨⟨197757388723,0,197757388723,0,197757388723,0,197757388723,0⟩,⟨18040460172423,19347353260900,16452267687357,17820890072450,16643338652650,18009826401508,15038041080743,16459502536409⟩⟩,⟨⟨197723233858,0,197723233858,0,197723233858,0,197723233858,0⟩,⟨13526019586083,13087399421676,13723008701695,13382307181313,14029696686233,13685609080198,14199552706199,13942667629961⟩⟩,⟨⟨101635577908,0,101635577908,0,101635577908,0,101635577908,0⟩,⟨10581069696994,10792310950878,9827724374069,10102506759756,9939414785825,10211999880924,9168462319501,9497634671243⟩⟩]
theorem z4_7_17_r : Q.admits grid (4,7,17) (⟨830,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z4_7_17_rb = true := by decide +kernel
def z4_7_18_lb : Bill := [⟨⟨0,197416410052,0,197416410052,0,197416410052,0,197416410052⟩,⟨19466833057158,21243988692759,17760530750165,19630301228904,17958510187794,19826741674198,16227187471733,18177401015033⟩⟩,⟨⟨0,74073507,0,74073507,0,74073507,0,74073507⟩,⟨13087272120336,12380873510961,13381500402253,12815598583294,13685655895736,13117419424186,13941928197274,13498058570986⟩⟩,⟨⟨0,35451673976,0,35451673976,0,35451673976,0,35451673976⟩,⟨10826005683725,11027947018705,10092557466256,10388319454211,10204956674231,10499159632760,9446162291535,9823414681988⟩⟩]
theorem z4_7_18_l : Q.admits grid (4,7,18) (⟨831,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 z4_7_18_lb = true := by decide +kernel
def z4_7_18_rb : Bill := [⟨⟨197416410052,0,197416410052,0,197416410052,0,197416410052,0⟩,⟨21279369471513,22986077854408,19617125020983,21431914491843,19815714802867,21630507331427,18117419707629,20026982160534⟩⟩,⟨⟨74073507,0,74073507,0,74073507,0,74073507,0⟩,⟨12380994293779,11485232225134,12815789660896,12082069020399,13117406126397,12383690070182,13498152278575,12906520782903⟩⟩,⟨⟨35451673976,0,35451673976,0,35451673976,0,35451673976,0⟩,⟨11036119619624,11117418463876,10386685150015,10577047399658,10497830064103,10688195399237,9812017296009,10098013891639⟩⟩]
theorem z4_7_18_r : Q.admits grid (4,7,18) (⟨832,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 z4_7_18_rb = true := by decide +kernel
theorem z4_7_19_ : Q.admits grid (4,7,19) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_20_ : Q.admits grid (4,7,20) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_21_ : Q.admits grid (4,7,21) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_7_22_l : Q.admits grid (4,7,22) (⟨840,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_7_22_r : Q.admits grid (4,7,22) (⟨842,29⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z4_7_23_l : Q.admits grid (4,7,23) (⟨844,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_7_23_r : Q.admits grid (4,7,23) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z4_7_24_ : Q.admits grid (4,7,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z4_8_8_ : Q.admits grid (4,8,8) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_9_ : Q.admits grid (4,8,9) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_10_ : Q.admits grid (4,8,10) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_11_ : Q.admits grid (4,8,11) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_12_ : Q.admits grid (4,8,12) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_13_ : Q.admits grid (4,8,13) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_14_ : Q.admits grid (4,8,14) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_15_ : Q.admits grid (4,8,15) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_16_ : Q.admits grid (4,8,16) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_17_ : Q.admits grid (4,8,17) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_18_ : Q.admits grid (4,8,18) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_19_ : Q.admits grid (4,8,19) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_20_ : Q.admits grid (4,8,20) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_21_ : Q.admits grid (4,8,21) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_22_ : Q.admits grid (4,8,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_8_23_l : Q.admits grid (4,8,23) (⟨845,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z4_8_23_rl : Q.admits grid (4,8,23) (⟨874,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z4_8_23_rrb : Bill := [⟨⟨5740367,11307831,5740367,11307831,5740367,11307831,5740367,11307831⟩,⟨121547432678198,132378617535012,104362892753563,115194077610377,111658412900159,122489597756973,94473872975523,105305057832337⟩⟩,⟨⟨4253463,8378810,4253463,8378810,4253463,8378810,4253463,8378810⟩,⟨66436211344644,77267396201459,49251671420009,60082856276823,56547191566605,67378376423419,39362651641969,50193836498784⟩⟩]
theorem z4_8_23_rr : Q.admits grid (4,8,23) (⟨912,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 1353176275372444140733504113722345920407766012409401798759735454093507861032768915150785539592795673357219806248086490095448585436226712772622704505920410156250000000000000000000000000000000000000000000000000 178839699929 z4_8_23_rrb = true := by decide +kernel
theorem z4_8_24_ : Q.admits grid (4,8,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z4_9_9_ : Q.admits grid (4,9,9) (⟨789,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_10_ : Q.admits grid (4,9,10) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_11_ : Q.admits grid (4,9,11) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_12_ : Q.admits grid (4,9,12) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_13_ : Q.admits grid (4,9,13) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_14_ : Q.admits grid (4,9,14) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_15_ : Q.admits grid (4,9,15) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_16_ : Q.admits grid (4,9,16) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_17_ : Q.admits grid (4,9,17) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_18_ : Q.admits grid (4,9,18) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_19_ : Q.admits grid (4,9,19) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_20_ : Q.admits grid (4,9,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_21_ : Q.admits grid (4,9,21) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_22_ : Q.admits grid (4,9,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_23_ : Q.admits grid (4,9,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_9_24_ : Q.admits grid (4,9,24) (⟨1032,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_10_10_ : Q.admits grid (4,10,10) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_10_11_ : Q.admits grid (4,10,11) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z4_10_12_ : Q.admits grid (4,10,12) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
