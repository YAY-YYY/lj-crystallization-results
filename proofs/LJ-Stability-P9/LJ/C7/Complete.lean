import LJ.C7.J000
import LJ.C7.J001
import LJ.C7.J002
import LJ.C7.J003
import LJ.C7.J004
import LJ.C7.J005
import LJ.C7.J006
import LJ.C7.J007
import LJ.C7.J008
import LJ.C7.J009
import LJ.C7.J010
import LJ.C7.J011
import LJ.C7.J012
import LJ.C7.J013
import LJ.C7.J014
import LJ.C7.J015
import LJ.C7.J016
import LJ.C7.J017
import LJ.C7.J018
import LJ.C7.J019
import LJ.C7.J020
import LJ.C7.J021
import LJ.C7.J022
import LJ.C7.J023
import LJ.C7.J024
import LJ.C7.J025
import LJ.C7.J026
import LJ.C7.J027
import LJ.C7.J028
import LJ.C7.J029
import LJ.C7.J030
import LJ.C7.J031
import LJ.C7.J032
import LJ.C7.J033
import LJ.C7.J034
import LJ.C7.J035
import LJ.C7.J036
import LJ.C7.J037
import LJ.C7.J038
import LJ.C7.J039
import LJ.C7.J040
import LJ.C7.J041
import LJ.C7.J042
import LJ.C7.J043
import LJ.C7.J044
import LJ.C7.J045
import LJ.C7.J046
import LJ.C7.J047
import LJ.C7.J048
import LJ.C7.J049
import LJ.C7.J050

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.C7
open LJ.Tri LJ.Pack
open LJ.Edge
def checkedRows : List Index := keys000 ++ (keys001 ++ (keys002 ++ (keys003 ++ (keys004 ++ (keys005 ++ (keys006 ++ (keys007 ++ (keys008 ++ (keys009 ++ (keys010 ++ (keys011 ++ (keys012 ++ (keys013 ++ (keys014 ++ (keys015 ++ (keys016 ++ (keys017 ++ (keys018 ++ (keys019 ++ (keys020 ++ (keys021 ++ (keys022 ++ (keys023 ++ (keys024 ++ (keys025 ++ (keys026 ++ (keys027 ++ (keys028 ++ (keys029 ++ (keys030 ++ (keys031 ++ (keys032 ++ (keys033 ++ (keys034 ++ (keys035 ++ (keys036 ++ (keys037 ++ (keys038 ++ (keys039 ++ (keys040 ++ (keys041 ++ (keys042 ++ (keys043 ++ (keys044 ++ (keys045 ++ (keys046 ++ (keys047 ++ (keys048 ++ (keys049 ++ (keys050))))))))))))))))))))))))))))))))))))))))))))))))))
theorem every_row (g : Discount) : ∀ r ∈ checkedRows, Q.Covered grid (book g offers) r cube :=
  List.forall_mem_append.mpr ⟨ok000 g,
  List.forall_mem_append.mpr ⟨ok001 g,
  List.forall_mem_append.mpr ⟨ok002 g,
  List.forall_mem_append.mpr ⟨ok003 g,
  List.forall_mem_append.mpr ⟨ok004 g,
  List.forall_mem_append.mpr ⟨ok005 g,
  List.forall_mem_append.mpr ⟨ok006 g,
  List.forall_mem_append.mpr ⟨ok007 g,
  List.forall_mem_append.mpr ⟨ok008 g,
  List.forall_mem_append.mpr ⟨ok009 g,
  List.forall_mem_append.mpr ⟨ok010 g,
  List.forall_mem_append.mpr ⟨ok011 g,
  List.forall_mem_append.mpr ⟨ok012 g,
  List.forall_mem_append.mpr ⟨ok013 g,
  List.forall_mem_append.mpr ⟨ok014 g,
  List.forall_mem_append.mpr ⟨ok015 g,
  List.forall_mem_append.mpr ⟨ok016 g,
  List.forall_mem_append.mpr ⟨ok017 g,
  List.forall_mem_append.mpr ⟨ok018 g,
  List.forall_mem_append.mpr ⟨ok019 g,
  List.forall_mem_append.mpr ⟨ok020 g,
  List.forall_mem_append.mpr ⟨ok021 g,
  List.forall_mem_append.mpr ⟨ok022 g,
  List.forall_mem_append.mpr ⟨ok023 g,
  List.forall_mem_append.mpr ⟨ok024 g,
  List.forall_mem_append.mpr ⟨ok025 g,
  List.forall_mem_append.mpr ⟨ok026 g,
  List.forall_mem_append.mpr ⟨ok027 g,
  List.forall_mem_append.mpr ⟨ok028 g,
  List.forall_mem_append.mpr ⟨ok029 g,
  List.forall_mem_append.mpr ⟨ok030 g,
  List.forall_mem_append.mpr ⟨ok031 g,
  List.forall_mem_append.mpr ⟨ok032 g,
  List.forall_mem_append.mpr ⟨ok033 g,
  List.forall_mem_append.mpr ⟨ok034 g,
  List.forall_mem_append.mpr ⟨ok035 g,
  List.forall_mem_append.mpr ⟨ok036 g,
  List.forall_mem_append.mpr ⟨ok037 g,
  List.forall_mem_append.mpr ⟨ok038 g,
  List.forall_mem_append.mpr ⟨ok039 g,
  List.forall_mem_append.mpr ⟨ok040 g,
  List.forall_mem_append.mpr ⟨ok041 g,
  List.forall_mem_append.mpr ⟨ok042 g,
  List.forall_mem_append.mpr ⟨ok043 g,
  List.forall_mem_append.mpr ⟨ok044 g,
  List.forall_mem_append.mpr ⟨ok045 g,
  List.forall_mem_append.mpr ⟨ok046 g,
  List.forall_mem_append.mpr ⟨ok047 g,
  List.forall_mem_append.mpr ⟨ok048 g,
  List.forall_mem_append.mpr ⟨ok049 g,
    ok050 g⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem cover : checkedRows = Mesh.rows grid.size := by decide +kernel
theorem paid_all (g : Discount) : LJ.Q.Complete grid (book g offers) := by
  unfold LJ.Q.Complete
  rw [← cover]
  exact every_row g
end LJ.C7
