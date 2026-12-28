import LJ.Tight.Span

/-! A finite integer certificate for the closest-bond estimate.
Each block evaluates a list of adjacent radial intervals, split
in the direction variable (two halves). The kernel verifies all signs. -/
namespace LJ.Stability.Bond.Refined.Cert

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

def table : List Row := [
  ⟨750000, 1804140820903, -2278914721130, 3038552961507⟩,
  ⟨775000, 265843506790, -335802324356, 447736432474⟩,
  ⟨825000, 260100288611, -328547732973, 438063643964⟩,
  ⟨875000, 104709297053, -132264375215, 176352500287⟩,
  ⟨925000, 634297289603, 819795097146, 1045997210128⟩,
  ⟨950000, 2445220057479, 114173149964, -2331046907507⟩,
  ⟨1025000, 698093446032, 141671966120, 103804181548⟩,
  ⟨1075000, 168263271027, 53463296002, -114799975017⟩,
  ⟨1125000, 86516637121, 19048219870, 122009861611⟩,
  ⟨1150000, 51029237542, -64457984254, 85943979005⟩,
  ⟨1175000, 434200441849, 225509071713, -174697817291⟩,
  ⟨1250000, 42482900773, -53662611492, 71550148657⟩,
  ⟨1325000, 90885176004, 6516882819, 23110947956⟩,
  ⟨1350000, 118617789287, 63907967475, -54709821804⟩,
  ⟨1375000, 98699266967, -1348324069, -48745505766⟩,
  ⟨1425000, 6157348828, 0, 12314697640⟩,
  ⟨1475000, 29792268135, 16309829054, 55507078990⟩,
  ⟨1525000, 6551644673, 4660322372, 11938208736⟩,
  ⟨1550000, 3276694736, 0, 6553389455⟩,
  ⟨1575000, 46330592120, 2532120461, -43798471650⟩,
  ⟨1625000, 23775929850, 12686416618, 14661807972⟩,
  ⟨1675000, 33427965654, -20204187658, -13223777989⟩,
  ⟨1700000, 17286459128, 22414515644, 5950726370⟩,
  ⟨1850000, 31617541041, 4147377667, 104381443⟩,
  ⟨2000000, 20930506540, 3010165803, -1150021⟩,
  ⟨2150000, 8916764523, 1360138810, -41506⟩,
  ⟨2300000, 5938173717, 830324760, 23960⟩,
  ⟨2450000, 7384773413, 829215905, 63709⟩,
  ⟨2600000, 1702018431, 238524387, -97953⟩,
  ⟨2750000, 2139310679, 241789703, 52618⟩,
  ⟨2900000, 1193933899, 125268899, -6187⟩,
  ⟨3100000, 2339158298, 230402100, 1223⟩,
  ⟨3600000, 1260434836, 110775330, -52⟩,
  ⟨4100000, 497339758, 38204960, 1⟩,
  ⟨4600000, 222861701, 15272054, 0⟩,
  ⟨5100000, 108388394, 6700221, 0⟩,
  ⟨5600000, 56371913, 3173976, 0⟩,
  ⟨6100000, 31213211, 1613167, 0⟩,
  ⟨6600000, 9989212, 458254, 0⟩,
  ⟨6825000, 13999048, 629590, 0⟩]

theorem table_valid : table.all valid = true := by decide +kernel
theorem table_price : costOK table = true := by decide +kernel

theorem interval01 : Span table 763000 851441 :=
  chain_sound table 763000 851441 [785559, 801441, 810559, 835559] (by decide +kernel)

theorem interval02 : Span table 851441 951441 :=
  chain_sound table 851441 951441 [885559, 901441, 926441, 935559] (by decide +kernel)

theorem interval03 : Span table 951441 1026441 :=
  chain_sound table 951441 1026441 [973559, 985559, 998559, 1010559] (by decide +kernel)

theorem interval04 : Span table 1026441 1101441 :=
  chain_sound table 1026441 1101441 [1035559, 1048559, 1085559, 1098559] (by decide +kernel)

theorem interval05 : Span table 1101441 1160559 :=
  chain_sound table 1101441 1160559 [1126441, 1135559, 1148559, 1151441] (by decide +kernel)

theorem interval06 : Span table 1160559 1289441 :=
  chain_sound table 1160559 1289441 [1173559, 1201441, 1248559, 1251441] (by decide +kernel)

theorem interval07 : Span table 1289441 1326441 :=
  chain_sound table 1289441 1326441 [1298559, 1301441, 1310559, 1314441] (by decide +kernel)

theorem interval08 : Span table 1326441 1398559 :=
  chain_sound table 1326441 1398559 [1348559, 1351441, 1364441, 1373559] (by decide +kernel)

theorem interval09 : Span table 1398559 1464441 :=
  chain_sound table 1398559 1464441 [1401441, 1414441, 1451441, 1460559] (by decide +kernel)

theorem interval10 : Span table 1464441 1548559 :=
  chain_sound table 1464441 1548559 [1473559, 1476441, 1489441, 1526000] (by decide +kernel)

theorem interval11 : Span table 1548559 1614441 :=
  chain_sound table 1548559 1614441 [1564441, 1573559, 1598559, 1610559] (by decide +kernel)

theorem interval12 : Span table 1614441 1698559 :=
  chain_sound table 1614441 1698559 [1626441, 1648559, 1664441, 1689441] (by decide +kernel)

theorem interval13 : Span table 1698559 1776441 :=
  chain_sound table 1698559 1776441 [1714441, 1748559, 1760559, 1773559] (by decide +kernel)

theorem interval14 : Span table 1776441 1889441 :=
  chain_sound table 1776441 1889441 [1789441, 1798559, 1848559, 1864441] (by decide +kernel)

theorem interval15 : Span table 1889441 1926441 :=
  chain_sound table 1889441 1926441 [1898559, 1910559, 1914441, 1923559] (by decide +kernel)

theorem interval16 : Span table 1926441 2073559 :=
  chain_sound table 1926441 2073559 [1964441, 2014441, 2060559, 2064441] (by decide +kernel)

theorem interval17 : Span table 2073559 2210559 :=
  chain_sound table 2073559 2210559 [2076441, 2089441, 2114441, 2164441] (by decide +kernel)

theorem interval18 : Span table 2210559 2360559 :=
  chain_sound table 2210559 2360559 [2214441, 2223559, 2226441, 2239441] (by decide +kernel)

theorem interval19 : Span table 2360559 2526441 :=
  chain_sound table 2360559 2526441 [2373559, 2376441, 2389441, 2523559] (by decide +kernel)

theorem interval20 : Span table 2526441 2689441 :=
  chain_sound table 2526441 2689441 [2539441, 2560559, 2673559, 2676441] (by decide +kernel)

theorem interval21 : Span table 2689441 2989441 :=
  chain_sound table 2689441 2989441 [2823559, 2839441, 2876441, 2973559] (by decide +kernel)

theorem interval22 : Span table 2989441 3323559 :=
  chain_sound table 2989441 3323559 [3060559, 3123559, 3139441, 3289441] (by decide +kernel)

theorem interval23 : Span table 3323559 3639441 :=
  chain_sound table 3323559 3639441 [3376441, 3439441, 3560559, 3600000] (by decide +kernel)

theorem interval24 : Span table 3639441 4139441 :=
  chain_sound table 3639441 4139441 [3823559, 3876441, 4060559, 4100000] (by decide +kernel)

theorem interval25 : Span table 4139441 4639441 :=
  chain_sound table 4139441 4639441 [4323559, 4376441, 4560559, 4600000] (by decide +kernel)

theorem interval26 : Span table 4639441 5139441 :=
  chain_sound table 4639441 5139441 [4823559, 4876441, 5060559, 5100000] (by decide +kernel)

theorem interval27 : Span table 5139441 5639441 :=
  chain_sound table 5139441 5639441 [5323559, 5376441, 5560559, 5600000] (by decide +kernel)

theorem interval28 : Span table 5639441 6139441 :=
  chain_sound table 5639441 6139441 [5823559, 5876441, 6060559, 6100000] (by decide +kernel)

theorem interval29 : Span table 6139441 6639441 :=
  chain_sound table 6139441 6639441 [6285559, 6323559, 6376441, 6601441] (by decide +kernel)

theorem interval30 : Span table 6639441 7000000 :=
  chain_sound table 6639441 7000000 [6823559] (by decide +kernel)

theorem table_span : Span table D O :=
  (Span.join (Span.join (Span.join (Span.join
    (Span.join interval01 interval02)
    (Span.join interval03 interval04)) (Span.join
    (Span.join interval05 interval06)
    (Span.join interval07 interval08))) (Span.join (Span.join
    (Span.join interval09 interval10)
    (Span.join interval11 interval12)) (Span.join
    (Span.join interval13 interval14)
    (Span.join interval15 interval16)))) (Span.join (Span.join (Span.join
    (Span.join interval17 interval18)
    (Span.join interval19 interval20)) (Span.join
    (Span.join interval21 interval22)
    (Span.join interval23 interval24))) (Span.join (Span.join
    (Span.join interval25 interval26)
    (Span.join interval27 interval28))
    (Span.join interval29 interval30))))

theorem table_budget : Budget := budget table_valid table_price table_span.covers

end LJ.Stability.Bond.Refined.Cert
