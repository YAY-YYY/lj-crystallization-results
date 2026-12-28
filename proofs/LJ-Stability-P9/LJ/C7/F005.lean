import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z0_3_8_ : Q.admits grid (0,3,8) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_9_ : Q.admits grid (0,3,9) (⟨784,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_10_ : Q.admits grid (0,3,10) (⟨787,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_11_ : Q.admits grid (0,3,11) (⟨790,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_12_ : Q.admits grid (0,3,12) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_13_ : Q.admits grid (0,3,13) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_14_ : Q.admits grid (0,3,14) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_15_ : Q.admits grid (0,3,15) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_16_ : Q.admits grid (0,3,16) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_17_ : Q.admits grid (0,3,17) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_18_ : Q.admits grid (0,3,18) (⟨803,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_19_ : Q.admits grid (0,3,19) (⟨806,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_20_ll : Q.admits grid (0,3,20) (⟨863,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z0_3_20_lr : Q.admits grid (0,3,20) (⟨903,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 2558046216322707290458148587447749820016703750873761844642552463489133322980896282480492596538953682470360162998169894912000000000000000000000000000000000000000000000000000000000000000000000000000000000000 571477503479 [] = true := by decide +kernel
theorem z0_3_20_rll : Q.admits grid (0,3,20) (⟨59,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 1 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_3_20_rlr : Q.admits grid (0,3,20) (⟨893,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_3_20_rrll : Q.admits grid (0,3,20) (⟨61,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 1 Cell.right) 1 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_3_20_rrlr : Q.admits grid (0,3,20) (⟨920,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 1 Cell.right) 1 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
def z0_3_20_rrrlb : Bill := [⟨⟨167229974,23378750437,167229974,23378750437,167229974,23378750437,167229974,23378750437⟩,⟨109074019536927,116544173366124,106444051776992,113914205606188,100464527317943,107934681147140,97834559558008,105304713387204⟩⟩,⟨⟨12266294,1714827935,12266294,1714827935,12266294,1714827935,12266294,1714827935⟩,⟨53962798203374,61432952032570,51332830443438,58802984272635,45353305984389,52823459813586,42723338224454,50193492053650⟩⟩]
theorem z0_3_20_rrrl : Q.admits grid (0,3,20) (⟨951,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 1 Cell.right) 1 Cell.right) 0 Cell.left) 184377931327284085573843205766090922253431602159658339335497601821246661140235581695941260314772306880800246481675091968000000000000000000000000000000000000000000000000000000000000000000000000000000000000 3907613051 z0_3_20_rrrlb = true := by decide +kernel
theorem z0_3_20_rrrr : Q.admits grid (0,3,20) (⟨920,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 1 Cell.right) 1 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_3_21_ll : Q.admits grid (0,3,21) (⟨58,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_3_21_lrl : Q.admits grid (0,3,21) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 1 Cell.left) 1 0 [] = true := by decide +kernel
def z0_3_21_lrrlb : Bill := [⟨⟨23378750437,11574289949,23378750437,11574289949,23378750437,11574289949,23378750437,11574289949⟩,⟨110564648907075,115974590282513,105304713387204,110714654762642,101955156688091,107365098063529,96695221168220,102105162543658⟩⟩,⟨⟨1714827935,848972480,1714827935,848972480,1714827935,848972480,1714827935,848972480⟩,⟨55453427573521,60863368948960,50193492053650,55603433429089,46843935354537,52253876729975,41583999834666,46993941210104⟩⟩]
theorem z0_3_21_lrrl : Q.admits grid (0,3,21) (⟨959,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 4926889767259875752504944395993839855738356607296224191921212249934023299913395443561162830628939190339407911724864963393322050276678055524826049804687500000000000000000000000000000000000000000000000000000 228678741397 z0_3_21_lrrlb = true := by decide +kernel
theorem z0_3_21_lrrr : Q.admits grid (0,3,21) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z0_3_21_r : Q.admits grid (0,3,21) (⟨56,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z0_3_22_ : Q.admits grid (0,3,22) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_3_23_ : Q.admits grid (0,3,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_3_24_ : Q.admits grid (0,3,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_4_4_ : Q.admits grid (0,4,4) (⟨777,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_5_ : Q.admits grid (0,4,5) (⟨777,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_6_ : Q.admits grid (0,4,6) (⟨778,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_7_ : Q.admits grid (0,4,7) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_8_ : Q.admits grid (0,4,8) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_9_ : Q.admits grid (0,4,9) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_10_ : Q.admits grid (0,4,10) (⟨786,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_11_ : Q.admits grid (0,4,11) (⟨789,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_12_ : Q.admits grid (0,4,12) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_13_ : Q.admits grid (0,4,13) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_14_ : Q.admits grid (0,4,14) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_15_ : Q.admits grid (0,4,15) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_16_ : Q.admits grid (0,4,16) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_17_ : Q.admits grid (0,4,17) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_18_ : Q.admits grid (0,4,18) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_19_ : Q.admits grid (0,4,19) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_4_20_ll : Q.admits grid (0,4,20) (⟨862,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z0_4_20_lr : Q.admits grid (0,4,20) (⟨894,29⟩ : Cfg) (chop (chop cube 2 Cell.left) 2 Cell.right) 16479272766017382909520873116719711363989804324983209923868093887839871332052461458857897485248658919659341389599080448000000000000000000000000000000000000000000000000000000000000000000000000000000000000 4505471903 [] = true := by decide +kernel
def z0_4_20_rlllb : Bill := [⟨⟨167229974,23378750437,167229974,23378750437,167229974,23378750437,167229974,23378750437⟩,⟨106444051776992,113914205606188,101499541887972,108969695717169,102139305667500,109609459496696,97194795778480,104664949607676⟩⟩,⟨⟨12266294,1714827935,12266294,1714827935,12266294,1714827935,12266294,1714827935⟩,⟨51332830443438,58802984272635,46388320554418,53858474383615,47028084333946,54498238163142,42083574444926,49553728274123⟩⟩]
theorem z0_4_20_rlll : Q.admits grid (0,4,20) (⟨952,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 1 Cell.left) 737511725309343668282877829664712157951220299374408620657852033692001789234444284283898870005553562236746339302300975104000000000000000000000000000000000000000000000000000000000000000000000000000000000000 16330518431 z0_4_20_rlllb = true := by decide +kernel
def z0_4_20_rllrb : Bill := [⟨⟨167229974,23378750437,167229974,23378750437,167229974,23378750437,167229974,23378750437⟩,⟨101499541887972,108969695717169,96555031998952,104025185828149,97194795778480,104664949607676,92250285889460,99720439718657⟩⟩,⟨⟨12266294,1714827935,12266294,1714827935,12266294,1714827935,12266294,1714827935⟩,⟨46388320554418,53858474383615,41443810665399,48913964494595,42083574444926,49553728274123,37139064555906,44609218385103⟩⟩]
theorem z0_4_20_rllr : Q.admits grid (0,4,20) (⟨953,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 1 Cell.right) 34650115360204825253808545016445093202260425155483969636193235891925303783110431524340313051667486284852188412995698688000000000000000000000000000000000000000000000000000000000000000000000000000000000000 23799078097 z0_4_20_rllrb = true := by decide +kernel
def z0_4_20_rlrlb : Bill := [⟨⟨167229974,23378750437,167229974,23378750437,167229974,23378750437,167229974,23378750437⟩,⟨102139305667500,109609459496696,97194795778480,104664949607676,97834559558008,105304713387204,92890049668988,100360203498184⟩⟩,⟨⟨12266294,1714827935,12266294,1714827935,12266294,1714827935,12266294,1714827935⟩,⟨47028084333946,54498238163142,42083574444926,49553728274123,42723338224454,50193492053650,37778828335434,45248982164630⟩⟩]
theorem z0_4_20_rlrl : Q.admits grid (0,4,20) (⟨953,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.right) 1 Cell.left) 278654023705401493335450598492903420230420598158286310929368048598184722639339681178725605111908068502206499232994138521600000000000000000000000000000000000000000000000000000000000000000000000000000000000 18684784127 z0_4_20_rlrlb = true := by decide +kernel
theorem z0_4_20_rlrr : Q.admits grid (0,4,20) (⟨918,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_4_20_rr : Q.admits grid (0,4,20) (⟨863,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_4_21_llll : Q.admits grid (0,4,21) (⟨62,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
def z0_4_21_lllrb : Bill := [⟨⟨23378750437,11574289949,23378750437,11574289949,23378750437,11574289949,23378750437,11574289949⟩,⟨109609459496696,115019400872135,99720439718657,105130381094095,105304713387204,110714654762642,95415693609164,100825634984603⟩⟩,⟨⟨1714827935,848972480,1714827935,848972480,1714827935,848972480,1714827935,848972480⟩,⟨54498238163142,59908179538581,44609218385103,50019159760541,50193492053650,55603433429089,40304472275611,45714413651049⟩⟩]
theorem z0_4_21_lllr : Q.admits grid (0,4,21) (⟨953,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 2 Cell.left) 0 Cell.right) 591221840950472321121193415140827346452585851658741423345132140019862086027661141985674304982556559861088911061716565397691436767578125000000000000000000000000000000000000000000000000000000000000000000000 9055403129 z0_4_21_lllrb = true := by decide +kernel
theorem z0_4_21_llr : Q.admits grid (0,4,21) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
def z0_4_21_lrllb : Bill := [⟨⟨23378750437,11574289949,23378750437,11574289949,23378750437,11574289949,23378750437,11574289949⟩,⟨105304713387204,110714654762642,95415693609164,100825634984603,100999967277712,106409908653150,91110947499672,96520888875111⟩⟩,⟨⟨1714827935,848972480,1714827935,848972480,1714827935,848972480,1714827935,848972480⟩,⟨50193492053650,55603433429089,40304472275611,45714413651049,45888745944158,51298687319596,35999726166118,41409667541557⟩⟩]
theorem z0_4_21_lrll : Q.admits grid (0,4,21) (⟨954,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 Cell.left) 341307819239743468963970017153098142779788352254873240187914910267901841073164968210285402502441312453077568115856513715211776733398437500000000000000000000000000000000000000000000000000000000000000000000 16435136687 z0_4_21_lrllb = true := by decide +kernel
theorem z0_4_21_lrlr : Q.admits grid (0,4,21) (⟨920,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_4_21_lrrl : Q.admits grid (0,4,21) (⟨956,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 0 Cell.left) 6272062742875092587693144809366890133525227813144372392859318476305309997234498368086820454229273856043951186429447201713032760620117187500000000000000000000000000000000000000000000000000000000000000000000 70508973211 [] = true := by decide +kernel
theorem z0_4_21_lrrr : Q.admits grid (0,4,21) (⟨957,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 0 Cell.right) 2694225963670355881513913763441607465376042861695162851241769116505667360651742047242832499230090648275746178264594934169362030029296875000000000000000000000000000000000000000000000000000000000000000000000 103797719609 [] = true := by decide +kernel
theorem z0_4_21_rl : Q.admits grid (0,4,21) (⟨58,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_4_21_rrl : Q.admits grid (0,4,21) (⟨930,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 2 Cell.left) 25111582098226704078413049182584950902852134250722211555367431187419751122620092163438843643243584270116442535892299475589800888061523437500000000000000000000000000000000000000000000000000000000000000000000 91712536361 [] = true := by decide +kernel
theorem z0_4_21_rrr : Q.admits grid (0,4,21) (⟨60,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z0_4_22_ : Q.admits grid (0,4,22) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_4_23_ : Q.admits grid (0,4,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_4_24_ : Q.admits grid (0,4,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_5_5_ : Q.admits grid (0,5,5) (⟨778,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_6_ : Q.admits grid (0,5,6) (⟨778,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_7_ : Q.admits grid (0,5,7) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_8_ : Q.admits grid (0,5,8) (⟨780,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_9_ : Q.admits grid (0,5,9) (⟨782,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_10_ : Q.admits grid (0,5,10) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_11_ : Q.admits grid (0,5,11) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_12_ : Q.admits grid (0,5,12) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_13_ : Q.admits grid (0,5,13) (⟨792,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_14_ : Q.admits grid (0,5,14) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_5_15_ : Q.admits grid (0,5,15) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
