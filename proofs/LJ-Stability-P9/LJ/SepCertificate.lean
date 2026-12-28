import LJ.SepSpan

/-! A finite integer certificate for the closest-bond estimate.
Each block evaluates a list of adjacent radial intervals, split
in the direction variable (two halves). The kernel verifies all signs. -/
namespace LJ.Stability.Bond.Cert

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

def table : List Row := [
  ⟨750000, 2112130764751, -2667954650201, 3557272866935⟩,
  ⟨850000, 376218861928, -475223825583, 633631767444⟩,
  ⟨950000, 3327009614624, 983666233914, -1338293282591⟩,
  ⟨1050000, 493795542091, 60362142867, -30951254580⟩,
  ⟨1150000, 650346851067, 226707800330, 62465001670⟩,
  ⟨1250000, 83506531454, -56292592168, -27213939278⟩,
  ⟨1350000, 265545943524, 84093886568, -39932315766⟩,
  ⟨1450000, 49758501082, 8871203963, 49253623956⟩,
  ⟨1550000, 75298722303, 13814032615, -15759296995⟩,
  ⟨1700000, 89189067100, 14907421671, 112556945⟩,
  ⟨2000000, 37109562701, 5697882693, -1748608⟩,
  ⟨2300000, 15203998251, 1995266389, -892286⟩,
  ⟨2600000, 6292671717, 754816132, 626696⟩,
  ⟨2900000, 2093456294, 224851925, -417448⟩,
  ⟨3100000, 2259700041, 222685911, 248021⟩,
  ⟨3600000, 1269037115, 111580597, -10339⟩,
  ⟨4100000, 499341704, 38362461, 165⟩,
  ⟨4600000, 223764794, 15332642, -3⟩,
  ⟨5100000, 108819633, 6727369, 0⟩,
  ⟨5600000, 56596140, 3186789, 0⟩,
  ⟨6100000, 31325226, 1619016, 0⟩,
  ⟨6600000, 10069736, 462093, 0⟩,
  ⟨6825000, 14047660, 631743, 0⟩]

theorem table_valid : table.all valid = true := by decide +kernel
theorem table_price : costOK table = true := by decide +kernel

theorem interval01 : Span table 762000 973266 :=
  chain_sound table 762000 973266 [811266, 826734, 911266, 926734] (by decide +kernel)

theorem interval02 : Span table 973266 1161266 :=
  chain_sound table 973266 1161266 [1011266, 1026734, 1073266, 1126734] (by decide +kernel)

theorem interval03 : Span table 1161266 1326734 :=
  chain_sound table 1161266 1326734 [1173266, 1226734, 1273266, 1288734] (by decide +kernel)

theorem interval04 : Span table 1326734 1476734 :=
  chain_sound table 1326734 1476734 [1373266, 1388734, 1461266, 1473266] (by decide +kernel)

theorem interval05 : Span table 1476734 1673266 :=
  chain_sound table 1476734 1673266 [1488734, 1524000, 1573266, 1588734] (by decide +kernel)

theorem interval06 : Span table 1673266 1788734 :=
  chain_sound table 1673266 1788734 [1688734, 1761266, 1773266, 1776734] (by decide +kernel)

theorem interval07 : Span table 1788734 2061266 :=
  chain_sound table 1788734 2061266 [1838734, 1888734, 1923266, 1988734] (by decide +kernel)

theorem interval08 : Span table 2061266 2238734 :=
  chain_sound table 2061266 2238734 [2076734, 2088734, 2156000, 2223266] (by decide +kernel)

theorem interval09 : Span table 2238734 2561266 :=
  chain_sound table 2238734 2561266 [2361266, 2376734, 2523266, 2538734] (by decide +kernel)

theorem interval10 : Span table 2561266 2838734 :=
  chain_sound table 2561266 2838734 [2676734, 2750000, 2786633, 2823266] (by decide +kernel)

theorem interval11 : Span table 2838734 3323266 :=
  chain_sound table 2838734 3323266 [2876734, 3061266, 3123266, 3138734] (by decide +kernel)

theorem interval12 : Span table 3323266 3823266 :=
  chain_sound table 3323266 3823266 [3376734, 3438734, 3561266, 3638734] (by decide +kernel)

theorem interval13 : Span table 3823266 4323266 :=
  chain_sound table 3823266 4323266 [3876734, 4061266, 4100000, 4138734] (by decide +kernel)

theorem interval14 : Span table 4323266 4823266 :=
  chain_sound table 4323266 4823266 [4376734, 4561266, 4600000, 4638734] (by decide +kernel)

theorem interval15 : Span table 4823266 5323266 :=
  chain_sound table 4823266 5323266 [4876734, 5061266, 5100000, 5138734] (by decide +kernel)

theorem interval16 : Span table 5323266 5823266 :=
  chain_sound table 5323266 5823266 [5376734, 5561266, 5600000, 5638734] (by decide +kernel)

theorem interval17 : Span table 5823266 6286266 :=
  chain_sound table 5823266 6286266 [5876734, 6061266, 6100000, 6138734] (by decide +kernel)

theorem interval18 : Span table 6286266 6823266 :=
  chain_sound table 6286266 6823266 [6323266, 6376734, 6601734, 6638734] (by decide +kernel)

theorem interval19 : Span table 6823266 7000000 :=
  chain_sound table 6823266 7000000 [] (by decide +kernel)

theorem table_span : Span table D O :=
  (Span.join (Span.join (Span.join (Span.join
    (Span.join interval01 interval02)
    (Span.join interval03 interval04)) (Span.join
    (Span.join interval05 interval06)
    (Span.join interval07 interval08))) (Span.join (Span.join
    (Span.join interval09 interval10)
    (Span.join interval11 interval12)) (Span.join
    (Span.join interval13 interval14)
    (Span.join interval15 interval16)))) (Span.join
    (Span.join interval17 interval18) interval19))

theorem table_budget : Budget := budget table_valid table_price table_span.covers

end LJ.Stability.Bond.Cert
