import LJ.Q.Test
import LJ.Price9.Rows0
import LJ.Price9.Rows1
import LJ.Price9.Rows2
import LJ.Price9.Rows3

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem rows0 : atom0.QOK := by
  intro i hi
  change i < 24 at hi
  interval_cases i
  · exact row0_0
  · exact row0_1
  · exact row0_2
  · exact row0_3
  · exact row0_4
  · exact row0_5
  · exact row0_6
  · exact row0_7
  · exact row0_8
  · exact row0_9
  · exact row0_10
  · exact row0_11
  · exact row0_12
  · exact row0_13
  · exact row0_14
  · exact row0_15
  · exact row0_16
  · exact row0_17
  · exact row0_18
  · exact row0_19
  · exact row0_20
  · exact row0_21
  · exact row0_22
  · exact row0_23
theorem rows1 : atom1.QOK := by
  intro i hi
  change i < 24 at hi
  interval_cases i
  · exact row1_0
  · exact row1_1
  · exact row1_2
  · exact row1_3
  · exact row1_4
  · exact row1_5
  · exact row1_6
  · exact row1_7
  · exact row1_8
  · exact row1_9
  · exact row1_10
  · exact row1_11
  · exact row1_12
  · exact row1_13
  · exact row1_14
  · exact row1_15
  · exact row1_16
  · exact row1_17
  · exact row1_18
  · exact row1_19
  · exact row1_20
  · exact row1_21
  · exact row1_22
  · exact row1_23
theorem rows2 : atom2.QOK := by
  intro i hi
  change i < 24 at hi
  interval_cases i
  · exact row2_0
  · exact row2_1
  · exact row2_2
  · exact row2_3
  · exact row2_4
  · exact row2_5
  · exact row2_6
  · exact row2_7
  · exact row2_8
  · exact row2_9
  · exact row2_10
  · exact row2_11
  · exact row2_12
  · exact row2_13
  · exact row2_14
  · exact row2_15
  · exact row2_16
  · exact row2_17
  · exact row2_18
  · exact row2_19
  · exact row2_20
  · exact row2_21
  · exact row2_22
  · exact row2_23
theorem rows3 : atom3.QOK := by
  intro i hi
  change i < 24 at hi
  interval_cases i
  · exact row3_0
  · exact row3_1
  · exact row3_2
  · exact row3_3
  · exact row3_4
  · exact row3_5
  · exact row3_6
  · exact row3_7
  · exact row3_8
  · exact row3_9
  · exact row3_10
  · exact row3_11
  · exact row3_12
  · exact row3_13
  · exact row3_14
  · exact row3_15
  · exact row3_16
  · exact row3_17
  · exact row3_18
  · exact row3_19
  · exact row3_20
  · exact row3_21
  · exact row3_22
  · exact row3_23

theorem checked_rows : Q.QRows atoms :=
  List.forall_mem_cons.mpr ⟨rows0,
  List.forall_mem_cons.mpr ⟨rows1,
  List.forall_mem_cons.mpr ⟨rows2,
  List.forall_mem_cons.mpr ⟨rows3,
    by simp⟩⟩⟩⟩

end LJ.Price9
