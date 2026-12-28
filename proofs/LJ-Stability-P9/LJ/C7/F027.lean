import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z3_11_14_ : Q.admits grid (3,11,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_11_15_ : Q.admits grid (3,11,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_11_16_ : Q.admits grid (3,11,16) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_11_17_ : Q.admits grid (3,11,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_11_18_ : Q.admits grid (3,11,18) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_11_19_ : Q.admits grid (3,11,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_11_20_ : Q.admits grid (3,11,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_11_21_ : Q.admits grid (3,11,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_11_22_ : Q.admits grid (3,11,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_11_23_l : Q.admits grid (3,11,23) (⟨846,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
def z3_11_23_rlb : Bill := [⟨⟨172902,11307831,172902,11307831,172902,11307831,172902,11307831⟩,⟨50460221753776,72122591467405,34217480934961,55879850648590,39940350714034,61602720427663,23697609895219,45359979608848⟩⟩,⟨⟨128116,8378810,128116,8378810,128116,8378810,128116,8378810⟩,⟨27683754627651,28955620823733,24381237980381,27373529893099,26773721730366,29540291917538,23034518546955,26908915463279⟩⟩,⟨⟨57386,3753065,57386,3753065,57386,3753065,57386,3753065⟩,⟨1726918443106,-3125634862486,3384170035648,-17203562474,3836837215974,245067261601,5125743559055,2468425847051⟩⟩,⟨⟨760131191,49712579942,760131191,49712579942,760131191,49712579942,760131191,49712579942⟩,⟨8696918879649,6709090476459,9559942134455,8550675468868,8425221495293,7287566465228,9039861613611,8532327860250⟩⟩]
theorem z3_11_23_rl : Q.admits grid (3,11,23) (⟨876,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 1 Cell.left) 0 1 z3_11_23_rlb = true := by decide +kernel
theorem z3_11_23_rr : Q.admits grid (3,11,23) (⟨876,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_11_24_ll : Q.admits grid (3,11,24) (⟨1068,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z3_11_24_lrlb : Bill := [⟨⟨338103099,501500733,809128336,1208038588,545354203,812377389,1016379440,1518915245⟩,⟨77013354794829,79458736458541,51577158089102,57547182218766,69595169125124,73591393473855,44158972419398,51679839234080⟩⟩,⟨⟨6877014,6126116,4712405,2879203,5924586,4697474,3759978,1450561⟩,⟨28563804095946,28198525373005,25974574757032,26464146127413,29877721059431,29821596776969,25932193282740,26883036087080⟩⟩,⟨⟨3080376,2744031,2110797,1289662,2653761,2104109,1684182,649740⟩,⟨-3691113153760,-4484873726448,198645262777,-795049795397,-1142519111773,-2070031484276,1820207921206,796733185428⟩⟩,⟨⟨43713132193,40713408319,35065848776,27742483193,39908327490,35006201263,31261044073,22035276138⟩,⟨5908301228304,5393048855172,9037988452858,8578226362328,6485848481083,5956310662802,8831859253888,8445705726180⟩⟩]
theorem z3_11_24_lrl : Q.admits grid (3,11,24) (⟨1094,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z3_11_24_lrlb = true := by decide +kernel
theorem z3_11_24_lrrl : Q.admits grid (3,11,24) (⟨1118,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z3_11_24_lrrrlb : Bill := [⟨⟨854769661,995346632,1208038588,1407493715,1165646317,1358036065,1518915245,1770183147⟩,⟨68502959338654,70606810786998,57547182218766,60532194283598,62635616353968,65514889144821,51679839234080,55440272641421⟩⟩,⟨⟨4502660,3856634,2879203,1962602,3074018,2189886,1450561,295853⟩,⟨27888691942787,27820565517135,26467424962148,26621139115617,28722375677828,28843979087477,26882984103956,27257191549835⟩⟩,⟨⟨2016846,1727477,1289662,879095,1376924,980901,649740,132519⟩,⟨-2234352798967,-2744519461644,-778731647615,-1333253998031,-376268105491,-929180366985,796591255914,220127464911⟩⟩,⟨⟨34227945756,31647173391,27742483193,24080800401,28520738700,24988765160,22035276138,17422392170⟩,⟨7302473552183,7000716916837,8578640115965,8295181869519,7411159335609,7122332847120,8445704111314,8192953300204⟩⟩]
theorem z3_11_24_lrrrl : Q.admits grid (3,11,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 z3_11_24_lrrrlb = true := by decide +kernel
theorem z3_11_24_lrrrr : Q.admits grid (3,11,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_11_24_r : Q.admits grid (3,11,24) (⟨1062,22⟩ : Cfg) (chop cube 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_12_12_ : Q.admits grid (3,12,12) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_13_ : Q.admits grid (3,12,13) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_14_ : Q.admits grid (3,12,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_15_ : Q.admits grid (3,12,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_16_ : Q.admits grid (3,12,16) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_17_ : Q.admits grid (3,12,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_18_ : Q.admits grid (3,12,18) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_19_ : Q.admits grid (3,12,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_20_ : Q.admits grid (3,12,20) (⟨810,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_21_ : Q.admits grid (3,12,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_22_ : Q.admits grid (3,12,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_23_ : Q.admits grid (3,12,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_12_24_ll : Q.admits grid (3,12,24) (⟨1069,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z3_12_24_lrll : Q.admits grid (3,12,24) (⟨1116,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z3_12_24_lrlrlb : Bill := [⟨⟨1003883315,1202398412,1246678161,1493752227,1270957645,1522887608,1513752491,1814241423⟩,⟨54491828538473,57462772280213,44433761547339,48131430700863,47968947263544,51739288958247,37910880272410,42407947378897⟩⟩,⟨⟨3817404,2905123,2701634,1566198,2590057,1432306,1474287,93382⟩,⟨26240518461677,26456649130683,24317581521319,24750122300682,26446572837741,26889460831029,24280679139562,24957363674783⟩⟩,⟨⟨1709904,1301272,1210125,701537,1160147,641563,660367,41828⟩,⟨-273949862071,-789571013333,652359410105,123094117251,1326223118075,787825666246,2085429503852,1545346099728⟩⟩,⟨⟨31490453302,27846027974,27033121343,22497229624,26587388148,21962349789,22130056189,16613551439⟩,⟨8829418677509,8585358465687,9583301109419,9374028178556,8654366952682,8442047717850,9267880240390,9100393360147⟩⟩]
theorem z3_12_24_lrlrl : Q.admits grid (3,12,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 z3_12_24_lrlrlb = true := by decide +kernel
theorem z3_12_24_lrlrr : Q.admits grid (3,12,24) (⟨1138,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_12_24_lrrlll : Q.admits grid (3,12,24) (⟨1161,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.left) 0 1 [] = true := by decide +kernel
def z3_12_24_lrrllrllb : Bill := [⟨⟨1362643010,1475254275,1508319917,1633070925,1522887608,1648852590,1668564515,1806669239⟩,⟨54601030619230,56286351978340,49935359829555,51802362541611,51739288958247,53624459805598,47073618168572,49140470368869⟩⟩,⟨⟨2168714,1651206,1499252,925956,1432306,853431,762844,128180⟩,⟨26732827110060,26872742630831,25856510605319,26050933878393,26889512865630,27085498265881,25958045536996,26210798515117⟩⟩,⟨⟨971418,739614,671550,414757,641563,382271,341695,57415⟩,⟨46171269623,-232496653492,484543162327,202690958472,787942839729,503123188678,1188744969071,902280472337⟩⟩,⟨⟨24904188881,22836822959,22229789706,19939557186,21962349789,19649830609,19287950614,16752564836⟩,⟨8547505769478,8418527899763,8930086439582,8809985111104,8442049708480,8320589061438,8792762646314,8681484332716⟩⟩]
theorem z3_12_24_lrrllrll : Q.admits grid (3,12,24) (⟨1202,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 z3_12_24_lrrllrllb = true := by decide +kernel
def z3_12_24_lrrllrlrb : Bill := [⟨⟨1475254275,1535746131,1560029293,1627042304,1568506795,1636171921,1653281812,1727468094⟩,⟨56286351978340,57971673337451,51802362541611,53669365253668,53624459805598,55509630652949,49140470368869,51207322569166⟩⟩,⟨⟨21735530775,20013323032,19321979553,17414114025,19080624431,17154193124,16667073210,14554984117⟩,⟨8420622558954,8281253269037,8812028429392,8681065051168,8320776751627,8188309852242,8681568976165,8558864756946⟩⟩]
theorem z3_12_24_lrrllrlr : Q.admits grid (3,12,24) (⟨1203,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 z3_12_24_lrrllrlrb = true := by decide +kernel
theorem z3_12_24_lrrllrr : Q.admits grid (3,12,24) (⟨1182,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_12_24_lrrlr : Q.admits grid (3,12,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_12_24_lrrr : Q.admits grid (3,12,24) (⟨1119,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_12_24_rlll : Q.admits grid (3,12,24) (⟨1122,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z3_12_24_rllrllb : Bill := [⟨⟨1685562018,1565520632,1308082597,1164448747,1270334655,1124341559,892855234,723269674⟩,⟨55526769007911,57375603584673,47648878252130,49861075534784,51402081591870,53650615145113,43524190836088,46136087095223⟩⟩,⟨⟨14921479018,13858809711,11579833206,10308311036,11245668625,9953261168,7904022814,6402762493⟩,⟨8849635080632,8680884574253,9520831825296,9367543825598,8623898976637,8469918312143,9217863237593,9084219074909⟩⟩]
theorem z3_12_24_rllrll : Q.admits grid (3,12,24) (⟨1163,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.left) 0 1 z3_12_24_rllrllb = true := by decide +kernel
def z3_12_24_rllrlrlb : Bill := [⟨⟨1565520632,1505499939,1164448747,1092631822,1124341559,1051345011,723269674,638476894⟩,⟨57375603584673,58300020873054,49861075534784,50967174176111,53650615145113,54774881921735,46136087095223,47442035224791⟩⟩,⟨⟨13858809711,13327475057,10308311036,9672549951,9953261168,9307057440,6402762493,5652132333⟩,⟨8682155203259,8591938932417,9368822721270,9285772215978,8469932703803,8386502353295,9084200681126,9010467511582⟩⟩]
theorem z3_12_24_rllrlrl : Q.admits grid (3,12,24) (⟨1185,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z3_12_24_rllrlrlb = true := by decide +kernel
def z3_12_24_rllrlrrb : Bill := [⟨⟨1505499939,1445479246,1092631822,1020814897,1051345011,978348463,638476894,553684114⟩,⟨58300020873054,59224438161435,50967174176111,52073272817438,54774881921735,55899148698356,47442035224791,48747983354359⟩⟩,⟨⟨13327475057,12796140403,9672549951,9036788865,9307057440,8660853711,5652132333,4901502173⟩,⟨8594048943075,8499708243388,9287928431070,9200371113116,8386570698105,8298612099928,9010516929317,8931943462589⟩⟩]
theorem z3_12_24_rllrlrr : Q.admits grid (3,12,24) (⟨1185,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 z3_12_24_rllrlrrb = true := by decide +kernel
theorem z3_12_24_rllrr : Q.admits grid (3,12,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_12_24_rlr : Q.admits grid (3,12,24) (⟨1104,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_12_24_rr : Q.admits grid (3,12,24) (⟨1086,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_13_13_ : Q.admits grid (3,13,13) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_14_ : Q.admits grid (3,13,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_15_ : Q.admits grid (3,13,15) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_16_ : Q.admits grid (3,13,16) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_17_ : Q.admits grid (3,13,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_18_ : Q.admits grid (3,13,18) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_19_ : Q.admits grid (3,13,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_20_ : Q.admits grid (3,13,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_21_ : Q.admits grid (3,13,21) (⟨812,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_22_ : Q.admits grid (3,13,22) (⟨815,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_23_ : Q.admits grid (3,13,23) (⟨819,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_13_24_l : Q.admits grid (3,13,24) (⟨1053,22⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
def z3_13_24_rllllb : Bill := [⟨⟨1313430131,1170130502,992923461,829592165,890361327,720619897,569854657,380081561⟩,⟨47566517449911,49773567182427,40727128771134,43242699085968,43562601108745,46176898009922,36723212429968,39646029913463⟩⟩,⟨⟨11627172378,10358608905,8789879241,7343984947,7881945437,6379305280,5044652299,3364681322⟩,⟨9526316795949,9374037074477,9997831580015,9862084020835,9216010338090,9081985112111,9638180106760,9524178315734⟩⟩]
theorem z3_13_24_rllll : Q.admits grid (3,13,24) (⟨1143,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z3_13_24_rllllb = true := by decide +kernel
def z3_13_24_rlllrlb : Bill := [⟨⟨1170130502,1098480687,829592165,747926517,720619897,635749183,380081561,285195013⟩,⟨49773567182427,50877092048684,43242699085968,44500484243385,46176898009922,47484046460510,39646029913463,41107438655211⟩⟩,⟨⟨10358608905,9724327169,7343984947,6621037800,6379305280,5627985202,3364681322,2524695834⟩,⟨9375149281075,9292648869148,9863145288083,9788476211274,9081971050020,9008011291271,9524090580614,9459777959975⟩⟩]
theorem z3_13_24_rlllrl : Q.admits grid (3,13,24) (⟨1165,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 z3_13_24_rlllrlb = true := by decide +kernel
def z3_13_24_rlllrrb : Bill := [⟨⟨1098480687,1026830873,747926517,666260869,635749183,550878468,285195013,190308465⟩,⟨50877092048684,51980616914942,44500484243385,45758269400803,47484046460510,48791194911098,41107438655211,42568847396958⟩⟩,⟨⟨9724327169,9090045433,6621037800,5898090654,5627985202,4876665124,2524695834,1684710345⟩,⟨9294960832688,9208003349506,9790716326305,9711304003425,9008068644497,8929263312248,9459719210796,9390327381003⟩⟩]
theorem z3_13_24_rlllrr : Q.admits grid (3,13,24) (⟨1165,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 z3_13_24_rlllrrb = true := by decide +kernel
theorem z3_13_24_rllr : Q.admits grid (3,13,24) (⟨1124,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_13_24_rlr : Q.admits grid (3,13,24) (⟨1105,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_13_24_rr : Q.admits grid (3,13,24) (⟨1087,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z3_14_14_ : Q.admits grid (3,14,14) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_14_15_ : Q.admits grid (3,14,15) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_14_16_ : Q.admits grid (3,14,16) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_14_17_ : Q.admits grid (3,14,17) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_14_18_ : Q.admits grid (3,14,18) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_14_19_ : Q.admits grid (3,14,19) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_14_20_ : Q.admits grid (3,14,20) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z3_14_21_ : Q.admits grid (3,14,21) (⟨813,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
