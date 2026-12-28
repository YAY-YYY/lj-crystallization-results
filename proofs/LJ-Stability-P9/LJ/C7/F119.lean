import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z11_18_24_lll : Q.admits grid (11,18,24) (⟨1108,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_18_24_llrl : Q.admits grid (11,18,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_18_24_llrr : Q.admits grid (11,18,24) (⟨1134,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_18_24_lrl : Q.admits grid (11,18,24) (⟨1115,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z11_18_24_lrrlb : Bill := [⟨⟨941832143,851230339,863615215,759977256,872817206,770712913,794600278,679459830⟩,⟨4089815427627,4428975936121,4052986212921,4538992235368,2210638519125,2659380527774,2180753741576,2781752416365⟩⟩]
theorem z11_18_24_lrrl : Q.admits grid (11,18,24) (⟨1139,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 z11_18_24_lrrlb = true := by decide +kernel
theorem z11_18_24_lrrr : Q.admits grid (11,18,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rl : Q.admits grid (11,18,24) (⟨1102,22⟩ : Cfg) (chop (chop cube 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rrlll : Q.admits grid (11,18,24) (⟨1168,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rrllr : Q.admits grid (11,18,24) (⟨1168,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rrlr : Q.admits grid (11,18,24) (⟨1148,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rrrl : Q.admits grid (11,18,24) (⟨1149,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rrrrl : Q.admits grid (11,18,24) (⟨1171,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rrrrrll : Q.admits grid (11,18,24) (⟨1212,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z11_18_24_rrrrrlrb : Bill := [⟨⟨341812356,353335965,365787520,378084522,362966913,375172927,386942077,399921484⟩,⟨21627923872325,25707469488578,23121779724620,27475118857211,17747063246020,22068191376689,19240919098315,23835840745321⟩⟩]
theorem z11_18_24_rrrrrlr : Q.admits grid (11,18,24) (⟨1213,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 0 1 z11_18_24_rrrrrlrb = true := by decide +kernel
theorem z11_18_24_rrrrrrl : Q.admits grid (11,18,24) (⟨1213,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rrrrrrrl : Q.admits grid (11,18,24) (⟨1234,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rrrrrrrrll : Q.admits grid (11,18,24) (⟨1276,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_18_24_rrrrrrrrlrl : Q.admits grid (11,18,24) (⟨1297,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.left) 0 1 [] = true := by decide +kernel
def z11_18_24_rrrrrrrrlrrlb : Bill := [⟨⟨413299222,402414362,402929512,391880053,404149478,393119383,393779767,382585074⟩,⟨21130691769202,23393928403163,21538379921818,23835840745321,20190674426928,22484108875191,20598362579544,22926021217349⟩⟩]
theorem z11_18_24_rrrrrrrrlrrl : Q.admits grid (11,18,24) (⟨1318,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.left) 0 1 z11_18_24_rrrrrrrrlrrlb = true := by decide +kernel
def z11_18_24_rrrrrrrrlrrrb : Bill := [⟨⟨407584580,381496053,383058003,356580165,385943483,359511446,361416905,334595558⟩,⟨20190674426928,22484108875191,20598362579544,22926021217349,19250657084654,21574289347218,19658345237270,22016201689376⟩⟩]
theorem z11_18_24_rrrrrrrrlrrr : Q.admits grid (11,18,24) (⟨1318,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 2 Cell.right) 1 Cell.right) 0 Cell.right) 0 1 z11_18_24_rrrrrrrrlrrrb = true := by decide +kernel
theorem z11_18_24_rrrrrrrrr : Q.admits grid (11,18,24) (⟨1255,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_19_19_ : Q.admits grid (11,19,19) (⟨817,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_19_20_ : Q.admits grid (11,19,20) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_19_21_ : Q.admits grid (11,19,21) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_19_22_ : Q.admits grid (11,19,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_19_23_ : Q.admits grid (11,19,23) (⟨825,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_19_24_lll : Q.admits grid (11,19,24) (⟨1109,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_19_24_llrl : Q.admits grid (11,19,24) (⟨1133,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_19_24_llrr : Q.admits grid (11,19,24) (⟨1135,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_19_24_lrl : Q.admits grid (11,19,24) (⟨1117,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z11_19_24_lrrlb : Bill := [⟨⟨1214541779,751414380,896959634,380901877,896959634,380901877,579377489,10389374⟩,⟨4048027534321,4534081220125,3848032609708,4475403526961,2185647316450,2786945861895,1998324562063,2744850353241⟩⟩]
theorem z11_19_24_lrrl : Q.admits grid (11,19,24) (⟨1140,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 z11_19_24_lrrlb = true := by decide +kernel
theorem z11_19_24_lrrr : Q.admits grid (11,19,24) (⟨1141,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rlll : Q.admits grid (11,19,24) (⟨1143,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rllr : Q.admits grid (11,19,24) (⟨1144,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rlr : Q.admits grid (11,19,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rrl : Q.admits grid (11,19,24) (⟨1127,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rrrl : Q.admits grid (11,19,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rrrrlll : Q.admits grid (11,19,24) (⟨1214,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z11_19_24_rrrrllrb : Bill := [⟨⟨436880382,393206270,359512602,313342755,359512602,313342755,282144822,233479240⟩,⟨22901767596478,27248009563645,24120094251881,28714699997026,19231126140612,23825731885756,20449452796015,25292422319137⟩⟩]
theorem z11_19_24_rrrrllr : Q.admits grid (11,19,24) (⟨1214,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 1 z11_19_24_rrrrllrb = true := by decide +kernel
theorem z11_19_24_rrrrlr : Q.admits grid (11,19,24) (⟨1193,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rrrrrll : Q.admits grid (11,19,24) (⟨1214,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rrrrrlrlll : Q.admits grid (11,19,24) (⟨1277,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z11_19_24_rrrrrlrllrlb : Bill := [⟨⟨406852519,372346745,348097856,312659469,377475187,342503107,318720525,282815830⟩,⟨21528429013184,23825731885756,22199683285380,24559077102447,20641814121465,22970162466284,21313068393661,23703507682974⟩⟩]
theorem z11_19_24_rrrrrlrllrl : Q.admits grid (11,19,24) (⟨1298,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.left) 0 1 z11_19_24_rrrrrlrllrlb = true := by decide +kernel
def z11_19_24_rrrrrlrllrrb : Bill := [⟨⟨400977466,353928304,321932767,273628928,361455116,313778616,282410418,233479240⟩,⟨20641814121465,22970162466284,21313068393661,23703507682974,19755199229745,22114593046812,20426453501941,22847938263502⟩⟩]
theorem z11_19_24_rrrrrlrllrr : Q.admits grid (11,19,24) (⟨1299,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.left) 2 Cell.right) 0 Cell.right) 0 1 z11_19_24_rrrrrlrllrrb = true := by decide +kernel
theorem z11_19_24_rrrrrlrlr : Q.admits grid (11,19,24) (⟨1256,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rrrrrlrr : Q.admits grid (11,19,24) (⟨1235,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rrrrrrl : Q.admits grid (11,19,24) (⟨1214,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_19_24_rrrrrrr : Q.admits grid (11,19,24) (⟨1214,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_20_20_l : Q.admits grid (11,20,20) (⟨846,29⟩ : Cfg) (chop cube 1 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_20_20_r : Q.admits grid (11,20,20) (⟨846,29⟩ : Cfg) (chop cube 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_20_21_ : Q.admits grid (11,20,21) (⟨820,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_20_22_ : Q.admits grid (11,20,22) (⟨822,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_20_23_ : Q.admits grid (11,20,23) (⟨824,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
def z11_20_24_llllb : Bill := [⟨⟨3753065,584950,3753065,363430,3753065,252670,3753065,31151⟩,⟨3542065601405,4214530167600,2027836905569,2845708865753,3531628922616,4326494637903,2030229165738,2969826794393⟩⟩,⟨⟨31328760131,4893403645,31328760131,3045001161,31328760131,2120799918,31328760131,272397434⟩,⟨5615428147918,5648466689121,5559324634169,5686021076617,4961537854070,5046201515145,4917345346773,5095039760267⟩⟩]
theorem z11_20_24_llll : Q.admits grid (11,20,24) (⟨1130,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 z11_20_24_llllb = true := by decide +kernel
theorem z11_20_24_lllr : Q.admits grid (11,20,24) (⟨1132,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_20_24_llr : Q.admits grid (11,20,24) (⟨1114,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_20_24_lr : Q.admits grid (11,20,24) (⟨1098,22⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_20_24_rlll : Q.admits grid (11,20,24) (⟨1143,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_20_24_rllr : Q.admits grid (11,20,24) (⟨1145,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_20_24_rlr : Q.admits grid (11,20,24) (⟨1125,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.left) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_20_24_rrl : Q.admits grid (11,20,24) (⟨1128,22⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_20_24_rrrl : Q.admits grid (11,20,24) (⟨1150,22⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_20_24_rrrrl : Q.admits grid (11,20,24) (⟨1172,22⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_20_24_rrrrrl : Q.admits grid (11,20,24) (⟨1193,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z11_20_24_rrrrrr : Q.admits grid (11,20,24) (⟨1194,22⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 2 Cell.right) 2 Cell.right) 2 Cell.right) 0 Cell.right) 2 Cell.right) 0 1 [] = true := by decide +kernel
theorem z11_21_21_ : Q.admits grid (11,21,21) (⟨821,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_21_22_ : Q.admits grid (11,21,22) (⟨823,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z11_21_23_ : Q.admits grid (11,21,23) (⟨826,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
