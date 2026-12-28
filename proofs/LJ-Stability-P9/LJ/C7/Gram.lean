import LJ.C7.Compare0
import LJ.C7.Compare1
import LJ.C7.Compare2
import LJ.C7.Compare3
import LJ.C7.Compare4
import LJ.C7.Compare5
import LJ.C7.Compare6

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
theorem gram_sound : ang.QMatches := by
  apply ang.qMatches_of_rows
  intro i hi
  change i ≤ 48 at hi
  interval_cases i
  · exact rowOK0
  · exact rowOK1
  · exact rowOK2
  · exact rowOK3
  · exact rowOK4
  · exact rowOK5
  · exact rowOK6
  · exact rowOK7
  · exact rowOK8
  · exact rowOK9
  · exact rowOK10
  · exact rowOK11
  · exact rowOK12
  · exact rowOK13
  · exact rowOK14
  · exact rowOK15
  · exact rowOK16
  · exact rowOK17
  · exact rowOK18
  · exact rowOK19
  · exact rowOK20
  · exact rowOK21
  · exact rowOK22
  · exact rowOK23
  · exact rowOK24
  · exact rowOK25
  · exact rowOK26
  · exact rowOK27
  · exact rowOK28
  · exact rowOK29
  · exact rowOK30
  · exact rowOK31
  · exact rowOK32
  · exact rowOK33
  · exact rowOK34
  · exact rowOK35
  · exact rowOK36
  · exact rowOK37
  · exact rowOK38
  · exact rowOK39
  · exact rowOK40
  · exact rowOK41
  · exact rowOK42
  · exact rowOK43
  · exact rowOK44
  · exact rowOK45
  · exact rowOK46
  · exact rowOK47
  · exact rowOK48
end LJ.C7
