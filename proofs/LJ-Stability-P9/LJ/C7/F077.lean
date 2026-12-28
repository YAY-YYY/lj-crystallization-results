import LJ.C7.Grid
import LJ.Q.Ledger

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge LJ.Edge.Tensor
theorem z5_8_23_l : Q.admits grid (5,8,23) (⟨843,29⟩ : Cfg) (chop cube 2 Cell.left) 0 1 [] = true := by decide +kernel
theorem z5_8_23_rlll : Q.admits grid (5,8,23) (⟨928,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z5_8_23_rllrlb : Bill := [⟨⟨5740367,11307831,5740367,11307831,5740367,11307831,5740367,11307831⟩,⟨111658412900159,122489597756973,94473872975523,105305057832337,110727291593472,121558476450286,93542751668836,104373936525650⟩⟩,⟨⟨4253463,8378810,4253463,8378810,4253463,8378810,4253463,8378810⟩,⟨56547191566605,67378376423419,39362651641969,50193836498784,55616070259918,66447255116732,38431530335282,49262715192097⟩⟩]
theorem z5_8_23_rllrl : Q.admits grid (5,8,23) (⟨995,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 2 Cell.right) 0 Cell.left) 2437903539997079188633005909804105410661231272876031877144349130411428538538833393469516738453813169249301591859429194377181978393429798693592402969443355686962604522705078125000000000000000000000000000000000 303084986683 z5_8_23_rllrlb = true := by decide +kernel
theorem z5_8_23_rllrrll : Q.admits grid (5,8,23) (⟨1013,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 2 Cell.right) 0 Cell.right) 0 Cell.left) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z5_8_23_rllrrlrb : Bill := [⟨⟨8524099,11307831,8524099,11307831,8524099,11307831,8524099,11307831⟩,⟨116142884021879,121558476450286,98958344097243,104373936525650,115677323368535,121092915796942,98492783443900,103908375872307⟩⟩,⟨⟨6316137,8378810,6316137,8378810,6316137,8378810,6316137,8378810⟩,⟨61031662688325,66447255116732,43847122763689,49262715192097,60566102034981,65981694463388,43381562110346,48797154538753⟩⟩]
theorem z5_8_23_rllrrlr : Q.admits grid (5,8,23) (⟨1055,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 2 Cell.right) 0 Cell.right) 0 Cell.left) 2 Cell.right) 34305431305275673779706172821224941343760818347916956122955843356973102054256172379318137912732197154382836379246754435937421387845926387100803367502521723508834838867187500000000000000000000000000000000000000 4149322733651 z5_8_23_rllrrlrb = true := by decide +kernel
theorem z5_8_23_rllrrrl : Q.admits grid (5,8,23) (⟨1013,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 2 Cell.right) 0 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z5_8_23_rllrrrrb : Bill := [⟨⟨8524099,11307831,8524099,11307831,8524099,11307831,8524099,11307831⟩,⟨115677323368535,121092915796942,98492783443900,103908375872307,115211762715192,120627355143599,98027222790556,103442815218963⟩⟩,⟨⟨6316137,8378810,6316137,8378810,6316137,8378810,6316137,8378810⟩,⟨60566102034981,65981694463388,43381562110346,48797154538753,60100541381638,65516133810045,42916001457002,48331593885409⟩⟩]
theorem z5_8_23_rllrrrr : Q.admits grid (5,8,23) (⟨1051,29⟩ : Cfg) (chop (chop (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.left) 2 Cell.right) 0 Cell.right) 0 Cell.right) 2 Cell.right) 1705484025386187550372550375913562629646558142855877782809446361877835444052032374572307925566100372101709018193305084033723355469779053285872549849955248646438121795654296875000000000000000000000000000000000 202772782687 z5_8_23_rllrrrrb = true := by decide +kernel
theorem z5_8_23_rlrl : Q.admits grid (5,8,23) (⟨929,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z5_8_23_rlrrlb : Bill := [⟨⟨5740367,11307831,5740367,11307831,5740367,11307831,5740367,11307831⟩,⟨109796170286785,120627355143599,101203900324467,112035085181281,107933927673410,118765112530225,99341657711093,110172842567907⟩⟩,⟨⟨4253463,8378810,4253463,8378810,4253463,8378810,4253463,8378810⟩,⟨54684948953231,65516133810045,46092678990913,56923863847727,52822706339857,63653891196671,44230436377539,55061621234353⟩⟩]
theorem z5_8_23_rlrrl : Q.admits grid (5,8,23) (⟨995,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.left) 1792663635449388551321454049644480684797011659060530957072395087957216902822989350603952262537195563164130836078130213533870535497854184193133875169223756529390811920166015625000000000000000000000000000000000 211150144439 z5_8_23_rlrrlb = true := by decide +kernel
theorem z5_8_23_rlrrr : Q.admits grid (5,8,23) (⟨958,29⟩ : Cfg) (chop (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.left) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_8_23_rrl : Q.admits grid (5,8,23) (⟨901,29⟩ : Cfg) (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 2 Cell.left) 0 1 [] = true := by decide +kernel
def z5_8_23_rrrlb : Bill := [⟨⟨5740367,11307831,5740367,11307831,5740367,11307831,5740367,11307831⟩,⟨107933927673410,118765112530225,99341657711093,110172842567907,104209442446662,115040627303476,95617172484344,106448357341159⟩⟩,⟨⟨4253463,8378810,4253463,8378810,4253463,8378810,4253463,8378810⟩,⟨52822706339857,63653891196671,44230436377539,55061621234353,49098221113108,59929405969923,40505951150791,51337136007605⟩⟩]
theorem z5_8_23_rrrl : Q.admits grid (5,8,23) (⟨968,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.left) 1903516300810409518521084781070801553088897159162253415374010197193093001347574914895114968886550586786878424606663886342077638975436726267054243777465671882964670658111572265625000000000000000000000000000000 229999208381 z5_8_23_rrrlb = true := by decide +kernel
theorem z5_8_23_rrrr : Q.admits grid (5,8,23) (⟨930,29⟩ : Cfg) (chop (chop (chop (chop cube 2 Cell.right) 0 Cell.right) 2 Cell.right) 1 Cell.right) 0 1 [] = true := by decide +kernel
theorem z5_8_24_ : Q.admits grid (5,8,24) (⟨1069,22⟩ : Cfg) cube 5165100799727152546582765262614646121293021194655572531029855923811805408312586756164112838862106692469737982432178326455653303981343306013387820007315016961545065910992040318863701001978173230728428532077233491313961127766924000000000000000000000000000000000000000000000000 491287443399 [] = true := by decide +kernel
theorem z5_9_9_ : Q.admits grid (5,9,9) (⟨789,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_10_ : Q.admits grid (5,9,10) (⟨791,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_11_ : Q.admits grid (5,9,11) (⟨794,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_12_ : Q.admits grid (5,9,12) (⟨796,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_13_ : Q.admits grid (5,9,13) (⟨797,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_14_ : Q.admits grid (5,9,14) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_15_ : Q.admits grid (5,9,15) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_16_ : Q.admits grid (5,9,16) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_17_ : Q.admits grid (5,9,17) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_18_ : Q.admits grid (5,9,18) (⟨805,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_19_ : Q.admits grid (5,9,19) (⟨807,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_20_ : Q.admits grid (5,9,20) (⟨809,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_21_ : Q.admits grid (5,9,21) (⟨811,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_22_ : Q.admits grid (5,9,22) (⟨814,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_23_ : Q.admits grid (5,9,23) (⟨818,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_9_24_ : Q.admits grid (5,9,24) (⟨1033,22⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_10_10_ : Q.admits grid (5,10,10) (⟨793,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_10_11_ : Q.admits grid (5,10,11) (⟨795,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_10_12_ : Q.admits grid (5,10,12) (⟨798,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_10_13_ : Q.admits grid (5,10,13) (⟨799,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_10_14_ : Q.admits grid (5,10,14) (⟨800,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_10_15_ : Q.admits grid (5,10,15) (⟨801,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_10_16_ : Q.admits grid (5,10,16) (⟨802,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
theorem z5_10_17_ : Q.admits grid (5,10,17) (⟨804,29⟩ : Cfg) cube 0 1 [] = true := by decide +kernel
end LJ.C7
