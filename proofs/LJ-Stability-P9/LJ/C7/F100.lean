import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z6_8_15_ : Q.admits grid (6,8,15) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_8_16_ : Q.admits grid (6,8,16) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_8_17_ : Q.admits grid (6,8,17) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_8_18_ : Q.admits grid (6,8,18) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_8_19_ : Q.admits grid (6,8,19) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_8_20_ : Q.admits grid (6,8,20) (⟨808,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_8_21_ : Q.admits grid (6,8,21) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_8_22_ : Q.admits grid (6,8,22) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_8_23_l : Q.admits grid (6,8,23) (⟨844,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_8_23_rl : Q.admits grid (6,8,23) (⟨873,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_8_23_rrll : Q.admits grid (6,8,23) (⟨930,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z6_8_23_rrlrb : Bill := [⟨⟨8524099,11307831,8524099,11307831,8524099,11307831,8524099,11307831⟩,⟨109625034875069,115040627303476,101032764912752,106448357341159,104102890497447,109518482925854,95510620535129,100926212963537⟩⟩,⟨⟨6316137,8378810,6316137,8378810,6316137,8378810,6316137,8378810⟩,⟨54513813541515,59929405969923,45921543579198,51337136007605,48991669163893,54407261592300,40399399201576,45814991629983⟩⟩]
theorem z6_8_23_rrlr : Q.admits grid (6,8,23) (⟨967,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 501506210426714257607748025275032666015869980009502296705170612743675187153079079796356866773165333690841691675804291735329145905359184750421652765339786128606647253036499023437500000000000000000000000000000 93805116199 z6_8_23_rrlrb = true := by decide +kernel
theorem z6_8_23_rrr : Q.admits grid (6,8,23) (⟨902,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
def z6_8_24_b : Bill := [⟨⟨11307831,118090,11307831,12423146,11307831,4307045,11307831,16612101⟩,⟨115040627303476,99851638462203,97856087378841,99370018054518,109518482925854,100015594345671,92333943001219,99533973937985⟩⟩,⟨⟨5018483,2593677,5018483,5260170,5018483,3501419,5018483,6167912⟩,⟨59929405969923,44740417128650,42744866045287,44258796720964,54407261592300,44904373012117,37222721667665,44422752604432⟩⟩]
theorem z6_8_24_ : Q.admits grid (6,8,24) (⟨1067,22⟩ : Cfg) cube 904641951203717486605086856588133211888915255399598640103806274034399348780740555951537749413195672877388435910188060797128545268052149255911912549756438783267785784945609729701524372258191533968918354976880000000000000000000000000000000000000000000000000000000000000000000 93805116199 z6_8_24_b = true := by decide +kernel
theorem z6_9_9_ : Q.admits grid (6,9,9) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_10_ : Q.admits grid (6,9,10) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_11_ : Q.admits grid (6,9,11) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_12_ : Q.admits grid (6,9,12) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_13_ : Q.admits grid (6,9,13) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_14_ : Q.admits grid (6,9,14) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_15_ : Q.admits grid (6,9,15) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_16_ : Q.admits grid (6,9,16) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_17_ : Q.admits grid (6,9,17) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_18_ : Q.admits grid (6,9,18) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_19_ : Q.admits grid (6,9,19) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_20_ : Q.admits grid (6,9,20) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_21_ : Q.admits grid (6,9,21) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_22_ : Q.admits grid (6,9,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_23_ : Q.admits grid (6,9,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_9_24_ : Q.admits grid (6,9,24) (⟨1033,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_10_ : Q.admits grid (6,10,10) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_11_ : Q.admits grid (6,10,11) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_12_ : Q.admits grid (6,10,12) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_13_ : Q.admits grid (6,10,13) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_14_ : Q.admits grid (6,10,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_15_ : Q.admits grid (6,10,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_16_ : Q.admits grid (6,10,16) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_17_ : Q.admits grid (6,10,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_18_lll : Q.admits grid (6,10,18) (⟨891,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z6_10_18_llrb : Bill := [⟨⟨199976214125,199976214125,199976214125,199976214125,99587353126,99587353126,99587353126,99587353126⟩,⟨1422817852360,328300171476,1495945303012,512813835001,1442070809851,358849334935,1512185489830,539104870690⟩⟩,⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2011085010072,1221839745047,2427553509433,1871118137002,2022659638341,1257024732538,2432831103277,1897403151656⟩⟩]
theorem z6_10_18_llr : Q.admits grid (6,10,18) (⟨891,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.right) 0 1 z6_10_18_llrb = true := by decide +kernel
theorem z6_10_18_lr : Q.admits grid (6,10,18) (⟨862,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_10_18_r : Q.admits grid (6,10,18) (⟨834,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_10_19_lll : Q.admits grid (6,10,19) (⟨893,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z6_10_19_llrb : Bill := [⟨⟨199976214125,199976214125,199976214125,199976214125,99587353126,99587353126,99587353126,99587353126⟩,⟨328300171476,-989176960017,512813835001,-688668883356,358849334935,-945293405899,539104870690,-650476573426⟩⟩,⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1221839745047,-143282929032,1871118137002,748437019799,1257024732538,-80227543789,1897403151656,799597055395⟩⟩]
theorem z6_10_19_llr : Q.admits grid (6,10,19) (⟨893,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.right) 0 1 z6_10_19_llrb = true := by decide +kernel
theorem z6_10_19_lr : Q.admits grid (6,10,19) (⟨865,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_10_19_r : Q.admits grid (6,10,19) (⟨836,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_10_20_ : Q.admits grid (6,10,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_21_ : Q.admits grid (6,10,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_22_ : Q.admits grid (6,10,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_23_ : Q.admits grid (6,10,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_10_24_ll : Q.admits grid (6,10,24) (⟨1069,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_10_24_lrl : Q.admits grid (6,10,24) (⟨1095,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z6_10_24_lrrl : Q.admits grid (6,10,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z6_10_24_lrrrlb : Bill := [⟨⟨948181182,1104326740,1301692851,1516757020,1099012827,1280296993,1452524496,1692727273⟩,⟨73559808972987,75896657288912,63576416610369,66795031012743,70294985776674,73008054289484,60311593414056,63906428013315⟩⟩,⟨⟨4073384,3355813,2448812,1460479,3380234,2547138,1755662,651803⟩,⟨32518939470555,32618351062816,30958377232165,31330836513565,32528895283143,32740281493879,30770900552359,31269979549453⟩⟩,⟨⟨1824564,1503147,1096880,654183,1514086,1140922,786402,291958⟩,⟨-621913040962,-1107297039707,748112405553,225481936214,148421731600,-355657576287,1396146795032,863892983270⟩⟩,⟨⟨32513056967,29646469805,26023138063,22074897750,29744024902,26415932395,23254105997,18844360340⟩,⟨4682473366044,4376872138656,5984248723819,5693188519984,4666430403232,4364538261124,5859359027902,5580081914639⟩⟩]
theorem z6_10_24_lrrrl : Q.admits grid (6,10,24) (⟨1139,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 z6_10_24_lrrrlb = true := by decide +kernel
theorem z6_10_24_lrrrr : Q.admits grid (6,10,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_10_24_r : Q.admits grid (6,10,24) (⟨1062,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_11_11_ : Q.admits grid (6,11,11) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_11_12_ : Q.admits grid (6,11,12) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_11_13_ : Q.admits grid (6,11,13) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_11_14_ : Q.admits grid (6,11,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_11_15_ : Q.admits grid (6,11,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_11_16_ : Q.admits grid (6,11,16) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_11_17_ : Q.admits grid (6,11,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z6_11_18_lllb : Bill := [⟨⟨199976214125,199976214125,199976214125,199976214125,99587353126,99587353126,99587353126,99587353126⟩,⟨1716965988340,518888971234,1734104554851,670839687382,1736772644101,550905494776,1750594707703,698098380429⟩⟩,⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2565154257275,1883000874874,2939895631602,2540796175287,2571677740142,1915160407768,2939455727475,2562966084807⟩⟩,⟨⟨0,0,196912863334,196912863334,0,0,196912863334,196912863334⟩,⟨2632681178368,979600900182,2947653945329,1445227228905,2664955997496,1025312955570,2976133790247,1485750757312⟩⟩]
theorem z6_11_18_lll : Q.admits grid (6,11,18) (⟨891,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.left) 0 1 z6_11_18_lllb = true := by decide +kernel
def z6_11_18_llrb : Bill := [⟨⟨199976214125,199976214125,199976214125,199976214125,99587353126,99587353126,99587353126,99587353126⟩,⟨1738146683426,670825105506,1684700444052,745053807875,1754700212779,698187365666,1698451320903,768301794990⟩⟩,⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2942813607931,2540564431976,3171169113859,3038001045028,2942374312214,2562905058556,3164823092611,3051670642423⟩⟩,⟨⟨196912863334,196912863334,0,0,196912863334,196912863334,0,0⟩,⟨2967477860446,1444837547260,3245563194723,1858521044164,2996264272724,1485822704198,3271107577637,1895057350977⟩⟩]
theorem z6_11_18_llr : Q.admits grid (6,11,18) (⟨891,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.right) 0 1 z6_11_18_llrb = true := by decide +kernel
theorem z6_11_18_lr : Q.admits grid (6,11,18) (⟨863,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_11_18_r : Q.admits grid (6,11,18) (⟨834,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
def z6_11_19_lllb : Bill := [⟨⟨199976214125,199976214125,199976214125,199976214125,99587353126,99587353126,99587353126,99587353126⟩,⟨518888971234,-944167592773,670839687382,-654126002771,550905494776,-897693286931,698098380429,-614021849568⟩⟩,⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨1883000874874,510067629032,2540796175287,1457800921725,1915160407768,572582972241,2562966084807,1506941382040⟩⟩,⟨⟨0,0,196912863334,196912863334,0,0,196912863334,196912863334⟩,⟨979600900182,-950674835424,1445227228905,-318974443982,1025312955570,-890560089204,1485750757312,-265644450289⟩⟩]
theorem z6_11_19_lll : Q.admits grid (6,11,19) (⟨894,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.left) 0 1 z6_11_19_lllb = true := by decide +kernel
def z6_11_19_llrb : Bill := [⟨⟨199976214125,199976214125,199976214125,199976214125,99587353126,99587353126,99587353126,99587353126⟩,⟨670825105506,-659167542157,745053807875,-456111851984,698187365666,-618911879696,768301794990,-421400118367⟩⟩,⟨⟨74536583109,74536583109,74536583109,74536583109,37118919644,37118919644,37118919644,37118919644⟩,⟨2540564431976,1449284836705,3038001045028,2218230549604,2562905058556,1498798931454,3051670642423,2256060546514⟩⟩,⟨⟨196912863334,196912863334,0,0,196912863334,196912863334,0,0⟩,⟨1444837547260,-342884257213,1858521044164,218487317747,1485822704198,-288927753080,1895057350977,266643897875⟩⟩]
theorem z6_11_19_llr : Q.admits grid (6,11,19) (⟨893,29⟩ : Cfg) (chop (chop (chop cube 0 Cell.left) 0 Cell.left) 1 Cell.right) 0 1 z6_11_19_llrb = true := by decide +kernel
theorem z6_11_19_lr : Q.admits grid (6,11,19) (⟨865,29⟩ : Cfg) (chop (chop cube 0 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_11_19_r : Q.admits grid (6,11,19) (⟨837,29⟩ : Cfg) (chop cube 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z6_11_20_ : Q.admits grid (6,11,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_11_21_ : Q.admits grid (6,11,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_11_22_ : Q.admits grid (6,11,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z6_11_23_ : Q.admits grid (6,11,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
