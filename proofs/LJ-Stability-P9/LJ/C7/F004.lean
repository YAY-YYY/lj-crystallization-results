import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z0_1_19_lllll : Q.admits grid (0,1,19) (⟨63,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_1_19_llllrl : Q.admits grid (0,1,19) (⟨65,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_1_19_llllrrll : Q.admits grid (0,1,19) (⟨69,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_1_19_llllrrlr : Q.admits grid (0,1,19) (⟨1069,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.left) 0 Cell.right) 190073136484711195086692820105831021007083663297458171553977010884409631280034573753057109507722674924818272739592864309370410156250000000000000000000000000000000000000000000000000000000000000000000000000 104789207723 [] = true := by decide +kernel
theorem z0_1_19_llllrrr : Q.admits grid (0,1,19) (⟨67,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z0_1_19_lllr : Q.admits grid (0,1,19) (⟨61,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z0_1_19_llrlll : Q.admits grid (0,1,19) (⟨1013,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.left) 1072222158136479896281762913739549381901018097868743266358347026509040542334308964970962974531665252093704589392863664871284082031250000000000000000000000000000000000000000000000000000000000000000000000000 105119742647 [] = true := by decide +kernel
theorem z0_1_19_llrllr : Q.admits grid (0,1,19) (⟨1006,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.left) 1 Cell.right) 4387301907341480267801550712223121127867123492019079763702759827051857867937465548217259242885282046106604692448986312768627929687500000000000000000000000000000000000000000000000000000000000000000000000 2419901287 [] = true := by decide +kernel
theorem z0_1_19_llrlrll : Q.admits grid (0,1,19) (⟨1041,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.left) 83280884591331082553263085430216207064792309056233343800829564633556170737277851698988604861847238040932486778728412798483837890625000000000000000000000000000000000000000000000000000000000000000000000000 91276440187 [] = true := by decide +kernel
theorem z0_1_19_llrlrlr : Q.admits grid (0,1,19) (⟨1036,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.left) 2 Cell.right) 9627830119730799221987706283590419762605984148810441503534652055630607999419923917581680939837729549609631889945890159875024414062500000000000000000000000000000000000000000000000000000000000000000000000 3584553149 [] = true := by decide +kernel
theorem z0_1_19_llrlrr : Q.admits grid (0,1,19) (⟨976,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_1_19_llrrl : Q.admits grid (0,1,19) (⟨63,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_1_19_llrrrl : Q.admits grid (0,1,19) (⟨65,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_1_19_llrrrr : Q.admits grid (0,1,19) (⟨1008,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 0 Cell.right) 1 Cell.right) 5710343686438308609243064546788036854093052874497397244972866196153110708414705423874243475842047365120368049707012148241970214843750000000000000000000000000000000000000000000000000000000000000000000000 2926002971 [] = true := by decide +kernel
theorem z0_1_19_lrllllll : Q.admits grid (0,1,19) (⟨1069,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 1 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.left) 75816819933934366073349518764710518135578179388090915308641421835253737784049135739031329944357537510785307599669056830798046875000000000000000000000000000000000000000000000000000000000000000000000000000 39433991753 [] = true := by decide +kernel
theorem z0_1_19_lrlllllr : Q.admits grid (0,1,19) (⟨1068,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 1 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.left) 0 Cell.right) 22260879900917732922381298128421683520984173290158460783457656796756126414170937507690423483488784433666339997322706678495605468750000000000000000000000000000000000000000000000000000000000000000000000000 27096247481 [] = true := by decide +kernel
theorem z0_1_19_lrllllr : Q.admits grid (0,1,19) (⟨1040,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 1 Cell.left) 0 Cell.left) 1 Cell.left) 2 Cell.right) 70847428346467137438126296898979682849604584547279147676767628226548535902922704059014203900680515668989586476269309517656542968750000000000000000000000000000000000000000000000000000000000000000000000000 27206425789 [] = true := by decide +kernel
theorem z0_1_19_lrlllrl : Q.admits grid (0,1,19) (⟨1041,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 1 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.left) 35952100113656271277477629626352647086122444149219812646315659574702042438336392995815256071034352711366824431702549780543115234375000000000000000000000000000000000000000000000000000000000000000000000000 67775974907 [] = true := by decide +kernel
theorem z0_1_19_lrlllrr : Q.admits grid (0,1,19) (⟨1041,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 1 Cell.left) 0 Cell.left) 1 Cell.right) 2 Cell.right) 81704516517448737352242743718064775777031172712383823701777845639694409417499061808765381632355171399851597290818833155360058593750000000000000000000000000000000000000000000000000000000000000000000000000 56356277191 [] = true := by decide +kernel
theorem z0_1_19_lrllr : Q.admits grid (0,1,19) (⟨988,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 1 Cell.left) 0 Cell.right) 76001174880538751372209879703157586836466447637709524277216862740765509560495179595142030861215830105890848071679848446940820312500000000000000000000000000000000000000000000000000000000000000000000000000 251555624401 [] = true := by decide +kernel
theorem z0_1_19_lrlr : Q.admits grid (0,1,19) (⟨921,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.left) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_1_19_lrrllll : Q.admits grid (0,1,19) (⟨1039,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.left) 30850909774223533197740267806360531993411015287651108813858627356772967297630766481417426361376920935990634806950739160094531250000000000000000000000000000000000000000000000000000000000000000000000000000 11254960271 [] = true := by decide +kernel
theorem z0_1_19_lrrlllr : Q.admits grid (0,1,19) (⟨1035,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 2 Cell.left) 0 Cell.right) 94391852552368372464485265627752012986472801960410411241127525699615280725334995968392379199719879210667315192454370149628906250000000000000000000000000000000000000000000000000000000000000000000000000 506187449 [] = true := by decide +kernel
theorem z0_1_19_lrrllrl : Q.admits grid (0,1,19) (⟨67,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_1_19_lrrllrr : Q.admits grid (0,1,19) (⟨1006,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.left) 2 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_1_19_lrrlrl : Q.admits grid (0,1,19) (⟨65,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_1_19_lrrlrr : Q.admits grid (0,1,19) (⟨1021,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 2 Cell.right) 1 Cell.right) 12098383898369392044956359310766344873634555677523392108435868592524930437806144132604270657028225624271222487073347256347149218750000000000000000000000000000000000000000000000000000000000000000000000000000 5178097599071 [] = true := by decide +kernel
theorem z0_1_19_lrrrl : Q.admits grid (0,1,19) (⟨979,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.left) 1327438446174678980875109290721570499430630397147381242980312673753796281650402799321542892870535566772321667849000917699187011718750000000000000000000000000000000000000000000000000000000000000000000000 1086140807 [] = true := by decide +kernel
theorem z0_1_19_lrrrr : Q.admits grid (0,1,19) (⟨950,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_1_19_rl : Q.admits grid (0,1,19) (⟨57,29⟩ : Cfg) (chop (chop cube 2 Cell.right) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_1_19_rrl : Q.admits grid (0,1,19) (⟨59,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_1_19_rrr : Q.admits grid (0,1,19) (⟨932,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 1 Cell.right) 373783328205884897398296146812742981623340207924225745052341940446925099973127799637386004136769264519152025009632590853004980468750000000000000000000000000000000000000000000000000000000000000000000000000 257820177647 [] = true := by decide +kernel
theorem z0_1_20_ : Q.admits grid (0,1,20) (⟨53,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_1_21_ : Q.admits grid (0,1,21) (⟨53,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_1_22_ : Q.admits grid (0,1,22) (⟨53,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_1_23_ : Q.admits grid (0,1,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_1_24_ : Q.admits grid (0,1,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_2_2_ : Q.admits grid (0,2,2) (⟨776,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_3_ : Q.admits grid (0,2,3) (⟨777,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_4_ : Q.admits grid (0,2,4) (⟨778,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_5_ : Q.admits grid (0,2,5) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_6_ : Q.admits grid (0,2,6) (⟨780,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_7_ : Q.admits grid (0,2,7) (⟨781,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_8_ : Q.admits grid (0,2,8) (⟨783,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_9_ : Q.admits grid (0,2,9) (⟨785,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_10_ : Q.admits grid (0,2,10) (⟨788,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_11_ : Q.admits grid (0,2,11) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_12_ : Q.admits grid (0,2,12) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_13_ : Q.admits grid (0,2,13) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_14_ : Q.admits grid (0,2,14) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_15_ : Q.admits grid (0,2,15) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_16_ : Q.admits grid (0,2,16) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_17_ : Q.admits grid (0,2,17) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_18_ : Q.admits grid (0,2,18) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_2_19_l : Q.admits grid (0,2,19) (⟨835,29⟩ : Cfg) (chop cube 0 Cell.left) 0 1 [] = true := by decide +kernel
theorem z0_2_19_r : Q.admits grid (0,2,19) (⟨873,29⟩ : Cfg) (chop cube 0 Cell.right) 64252426173607218577917704189865833435253014929471653903615195372172493694420326844664698351610365953911528267715260560569354651302695247139240564138162881135940551757812500000000000000000000000000000000 115806556049 [] = true := by decide +kernel
theorem z0_2_20_lll : Q.admits grid (0,2,20) (⟨59,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_2_20_llrl : Q.admits grid (0,2,20) (⟨945,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.left) 101511035796559277384534193048222470496163594881777475777564951789353106512398110510873346670517511072725664431865856000000000000000000000000000000000000000000000000000000000000000000000000000000000000 9728161 [] = true := by decide +kernel
theorem z0_2_20_llrr : Q.admits grid (0,2,20) (⟨921,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.left) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_2_20_lrll : Q.admits grid (0,2,20) (⟨61,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_2_20_lrlrl : Q.admits grid (0,2,20) (⟨63,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_2_20_lrlrrl : Q.admits grid (0,2,20) (⟨65,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 0 Cell.right) 1 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_2_20_lrlrrr : Q.admits grid (0,2,20) (⟨977,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.left) 0 Cell.right) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_2_20_lrrll : Q.admits grid (0,2,20) (⟨63,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_2_20_lrrlrl : Q.admits grid (0,2,20) (⟨65,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 0 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_2_20_lrrlrrl : Q.admits grid (0,2,20) (⟨67,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 0 Cell.right) 1 Cell.left) 1 0 [] = true := by decide +kernel
theorem z0_2_20_lrrlrrr : Q.admits grid (0,2,20) (⟨1006,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.left) 0 Cell.right) 0 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z0_2_20_lrrr : Q.admits grid (0,2,20) (⟨957,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.left) 2 Cell.right) 2 Cell.right) 2 Cell.right) 1456248921764475198044372311689835219187970385237564400295831709191700794523734374876196141751916550751925542304116585267200000000000000000000000000000000000000000000000000000000000000000000000000000000000 36624839849 [] = true := by decide +kernel
theorem z0_2_20_r : Q.admits grid (0,2,20) (⟨55,29⟩ : Cfg) (chop cube 2 Cell.right) 1 0 [] = true := by decide +kernel
theorem z0_2_21_ : Q.admits grid (0,2,21) (⟨53,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_2_22_ : Q.admits grid (0,2,22) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_2_23_ : Q.admits grid (0,2,23) (⟨54,29⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_2_24_ : Q.admits grid (0,2,24) (⟨54,22⟩ : Cfg) cube 1 0 [] = true := by decide +kernel
theorem z0_3_3_ : Q.admits grid (0,3,3) (⟨777,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_4_ : Q.admits grid (0,3,4) (⟨777,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_5_ : Q.admits grid (0,3,5) (⟨778,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_6_ : Q.admits grid (0,3,6) (⟨779,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z0_3_7_ : Q.admits grid (0,3,7) (⟨780,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
