import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z5_11_20_l : Q.admits grid (5,11,20) (⟨839,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
def z5_11_20_rlllb : Bill := [⟨⟨196912863334,196912863334,147684647501,147684647501,196912863334,196912863334,147684647501,147684647501⟩,⟨-20070363518,-647797514230,44762050380,-569294126998,49207880000,-566375832549,112177689775,-490107089029⟩⟩]
theorem z5_11_20_rlll : Q.admits grid (5,11,20) (⟨923,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 1 Cell.left) 0 Cell.left) 1 Cell.left) 0 1 z5_11_20_rlllb = true := by decide +kernel
def z5_11_20_rllrb : Bill := [⟨⟨147684647501,147684647501,98456431667,98456431667,147684647501,147684647501,98456431667,98456431667⟩,⟨44348102904,-573930035443,107498057320,-497490178438,112218978881,-494207222575,173571366115,-419921108841⟩⟩]
theorem z5_11_20_rllr : Q.admits grid (5,11,20) (⟨923,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 1 Cell.left) 0 Cell.left) 1 Cell.right) 0 1 z5_11_20_rllrb = true := by decide +kernel
def z5_11_20_rlrb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨1416502215770,365295525359,1781791913264,823042562841,1536232699607,539233748359,1887070734691,979468428371⟩⟩,⟨⟨196912863334,196912863334,98456431667,98456431667,196912863334,196912863334,98456431667,98456431667⟩,⟨48086134422,-579224388378,174349169729,-426321004005,115022572357,-500290631466,237705689114,-351671329577⟩⟩]
theorem z5_11_20_rlr : Q.admits grid (5,11,20) (⟨895,29⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 1 Cell.left) 0 Cell.right) 0 1 z5_11_20_rlrb = true := by decide +kernel
theorem z5_11_20_rr : Q.admits grid (5,11,20) (⟨867,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_11_21_ : Q.admits grid (5,11,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_11_22_ : Q.admits grid (5,11,22) (⟨816,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_11_23_ : Q.admits grid (5,11,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_11_24_lll : Q.admits grid (5,11,24) (⟨1089,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z5_11_24_llrb : Bill := [⟨⟨370685248,730062665,612401245,1213494659,441588607,871869383,683304605,1355301378⟩,⟨57092082974201,62470465298779,28224082529867,37219946047740,50704240337405,57143750478682,21836239893070,31893231227644⟩⟩,⟨⟨6727282,5075754,5616470,2854129,6401444,4424077,5290632,2202453⟩,⟨29736866801581,30425366913214,22819380977503,24795058020950,29086435362230,30123488088777,21698198136906,24071334368649⟩⟩,⟨⟨3013307,2273549,2515748,1278431,2867356,1981648,2369798,986530⟩,⟨1560025041974,669692148946,4054743358863,3149769721861,2736055310234,1820856249409,4897061554108,4001891245661⟩⟩,⟨⟨43114975116,36517370290,38677449121,27642318300,41813300824,33914021707,37375774829,25038969716⟩,⟨6969851228510,6572055288562,8670551639468,8465729162625,6804866203708,6447458927591,8242495988406,8105392700282⟩⟩]
theorem z5_11_24_llr : Q.admits grid (5,11,24) (⟨1093,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 z5_11_24_llrb = true := by decide +kernel
def z5_11_24_lrlb : Bill := [⟨⟨730062665,984162137,1071875502,1496881391,830327764,1134559785,1172140600,1647279039⟩,⟨62470465298779,67848847623357,37219946047740,46215809565614,57143750478682,63583260619960,31893231227644,41950222562218⟩⟩,⟨⟨33240440232,27709069594,25799679033,16547927795,31057816947,24435134666,23617055748,13273992868⟩,⟨6572037242172,6069646624556,8465696676936,8124858106341,6447890258992,5975235019452,8105889977563,7825301541137⟩⟩]
theorem z5_11_24_lrl : Q.admits grid (5,11,24) (⟨1096,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z5_11_24_lrlb = true := by decide +kernel
def z5_11_24_lrrlllb : Bill := [⟨⟨1089440082,1269128790,1270727080,1480630288,1302150159,1517290547,1483437157,1728792045⟩,⟨67848847623357,70538038785646,62440588108921,65581964420372,63583260619960,66803015690599,58175001105525,61846941325326⟩⟩,⟨⟨3424226,2598461,2591116,1626501,2446711,1458028,1613602,486067⟩,⟨31004573198962,31212924210400,30033306123086,30387732566840,30959190566807,31331739672599,29863996184209,30392193523067⟩⟩,⟨⟨1533791,1163911,1160621,728547,1095939,653084,722770,217720⟩,⟨-222840816180,-722935192122,441043859586,-74402855840,746895139498,224332134578,1334064936928,802075455552⟩⟩,⟨⟨29919765465,26620963052,26591620968,22738127806,26014742589,22065103030,22686598092,18182267784⟩,⟨6058991501895,5759050340123,6688684152197,6399527382720,5983670972062,5692415610008,6545040134340,6269846832230⟩⟩]
theorem z5_11_24_lrrlll : Q.admits grid (5,11,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 z5_11_24_lrrlllb = true := by decide +kernel
theorem z5_11_24_lrrllr : Q.admits grid (5,11,24) (⟨1162,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_11_24_lrrlr : Q.admits grid (5,11,24) (⟨1142,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z5_11_24_lrrrb : Bill := [⟨⟨1452014078,1275781277,1318959687,1098375422,1373955502,1171703176,1240901111,994297321⟩,⟨57032328594485,64219451515711,46215809565614,55211673083487,52766741591089,61014992329015,41950222562218,52007213896791⟩⟩,⟨⟨20066336925,15263533537,16440257799,10428761369,17939037171,12427133865,14312958046,7592361698⟩,⟨7248055432944,6662762018776,8126328228746,7619593141657,7000124684424,6454438854500,7795895351378,7343701035867⟩⟩]
theorem z5_11_24_lrrr : Q.admits grid (5,11,24) (⟨1120,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 z5_11_24_lrrrb = true := by decide +kernel
theorem z5_11_24_rll : Q.admits grid (5,11,24) (⟨1103,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z5_11_24_rlrllllb : Bill := [⟨⟨1739638167,1681307354,1269885533,1196874950,1464049955,1397107010,994297321,912674606⟩,⟨64219451515711,65117841880864,55211673083487,56336156023222,61014992329015,62046023671256,52007213896791,53264337813613⟩⟩,⟨⟨15400189450,14883814498,11241692760,10595364786,12960538059,12367924000,8802041369,8079474288⟩,⟨6662584619127,6575177509527,7619583836770,7540226990956,6453592198380,6370112896118,7342989214105,7269614498116⟩⟩]
theorem z5_11_24_rlrllll : Q.admits grid (5,11,24) (⟨1185,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z5_11_24_rlrllllb = true := by decide +kernel
def z5_11_24_rlrlllrb : Bill := [⟨⟨1681307354,1622976540,1196874950,1123864367,1397107010,1330164065,912674606,831051891⟩,⟨65117841880864,66016232246017,56336156023222,57460638962956,62046023671256,63077055013496,53264337813613,54521461730435⟩⟩,⟨⟨14883814498,14367439545,10595364786,9949036812,12367924000,11775309941,8079474288,7356907208⟩,⟨6574981558249,6483920498971,7540238401609,7456786839468,6369180831605,6281793594763,7268853884399,7191181998505⟩⟩]
theorem z5_11_24_rlrlllr : Q.admits grid (5,11,24) (⟨1185,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 z5_11_24_rlrlllrb = true := by decide +kernel
theorem z5_11_24_rlrllr : Q.admits grid (5,11,24) (⟨1165,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
def z5_11_24_rlrlrllb : Bill := [⟨⟨1506314914,1447984100,977843200,904832617,1196278175,1129335230,667806462,586183747⟩,⟨67813012976324,68711403341477,59709604842424,60834087782158,65139117697978,66170149040218,57035709564078,58292833480900⟩⟩,⟨⟨13334689640,12818314687,8656380863,8010052889,10590081824,9997467765,5911773048,5189205967⟩,⟨6287679795698,6184189336810,7266741332873,7168804701677,6109289384243,6008297622724,7030093840525,6936902600021⟩⟩]
theorem z5_11_24_rlrlrll : Q.admits grid (5,11,24) (⟨1186,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 z5_11_24_rlrlrllb = true := by decide +kernel
def z5_11_24_rlrlrlrb : Bill := [⟨⟨1447984100,1389653287,904832617,831822034,1129335230,1062392285,586183747,504561032⟩,⟨68711403341477,69609793706630,60834087782158,61958570721893,66170149040218,67201180382459,58292833480900,59549957397722⟩⟩,⟨⟨12818314687,12301939734,8010052889,7363724915,9997467765,9404853707,5189205967,4466638887⟩,⟨6184335568427,6076389028790,7169100917996,7066151678401,6008159915275,5902393945444,6936900489874,6838444803572⟩⟩]
theorem z5_11_24_rlrlrlr : Q.admits grid (5,11,24) (⟨1186,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 z5_11_24_rlrlrlrb = true := by decide +kernel
theorem z5_11_24_rlrlrr : Q.admits grid (5,11,24) (⟨1166,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_11_24_rlrr : Q.admits grid (5,11,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_11_24_rr : Q.admits grid (5,11,24) (⟨1087,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_12_12_ : Q.admits grid (5,12,12) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_12_13_ : Q.admits grid (5,12,13) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_12_14_ : Q.admits grid (5,12,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_12_15_ : Q.admits grid (5,12,15) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_12_16_ : Q.admits grid (5,12,16) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_12_17_ : Q.admits grid (5,12,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_12_18_l : Q.admits grid (5,12,18) (⟨835,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_12_18_rlll : Q.admits grid (5,12,18) (⟨919,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 1 Cell.left) 0 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_12_18_rllr : Q.admits grid (5,12,18) (⟨919,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 1 Cell.left) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_12_18_rlr : Q.admits grid (5,12,18) (⟨891,29⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_12_18_rr : Q.admits grid (5,12,18) (⟨863,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_12_19_l : Q.admits grid (5,12,19) (⟨837,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_12_19_rlll : Q.admits grid (5,12,19) (⟨921,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 1 Cell.left) 0 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_12_19_rllr : Q.admits grid (5,12,19) (⟨921,29⟩ : Cfg) (chop (chop (chop (chop cube 1 Cell.right) 1 Cell.left) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_12_19_rlr : Q.admits grid (5,12,19) (⟨893,29⟩ : Cfg) (chop (chop (chop cube 1 Cell.right) 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_12_19_rr : Q.admits grid (5,12,19) (⟨865,29⟩ : Cfg) (chop (chop cube 1 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_12_20_ll : Q.admits grid (5,12,20) (⟨867,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_12_20_lr : Q.admits grid (5,12,20) (⟨867,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_12_20_rll : Q.admits grid (5,12,20) (⟨895,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_12_20_rlr : Q.admits grid (5,12,20) (⟨895,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
def z5_12_20_rrb : Bill := [⟨⟨414720492,414720492,414720492,414720492,74536583109,74536583109,74536583109,74536583109⟩,⟨1708745053029,1219583304612,2720457227336,2377086573707,1828186282993,1365065951266,2795146035014,2473307351862⟩⟩,⟨⟨12266294,1714827935,12266294,1714827935,12266294,1714827935,12266294,1714827935⟩,⟨7310049725646,8119798552634,3638634652635,4509857505234,7015015610153,7831896693710,3338488017677,4215071578197⟩⟩]
theorem z5_12_20_rr : Q.admits grid (5,12,20) (⟨867,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 0 Cell.right) 0 1 z5_12_20_rrb = true := by decide +kernel
end LJ.C7
