import LJ.Double.Numbers
import LJ.C7.Offers

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option Elab.async false
namespace LJ.Price8
open LJ.Double LJ.Edge LJ.C7 LJ.Stability.Bond

def steps2 : List Step := [⟨163500,1983358670234526107000,91012⟩,⟨179500,16476013186792583500,98261⟩,⟨350000,672266167864609500,179514⟩]

theorem permit2 : Permit offer2 7 2 1190199 6337005 steps2 := by
  have hv : offer2.β = (↑(40:ℕ):ℝ)/100 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hv]; norm_num [d]
  · exact small_test (by decide +kernel)
  · exact large_test (by decide +kernel)
  · apply List.all_eq_true.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def steps3 : List Step := [⟨95700,87561150689500000,93219⟩,⟨155000,1999321036735727509700,111384⟩,⟨163500,462118738797780830,114382⟩,⟨305000,288500551896209470,172210⟩]

theorem permit3 : Permit offer3 15 6 715191 2594332 steps3 := by
  have hv : offer3.β = (↑(80:ℕ):ℝ)/100 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hv]; norm_num [d]
  · exact small_test (by decide +kernel)
  · exact large_test (by decide +kernel)
  · apply List.all_eq_true.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def steps4 : List Step := [⟨95700,304219632967500000,110859⟩,⟨100200,1026150131590000000,111849⟩,⟨129500,1988941178464821378000,119133⟩,⟨148000,8625678698939282900,124403⟩,⟨305000,1181823767266339100,182363⟩]

theorem permit4 : Permit offer4 19 8 428557 1452436 steps4 := by
  have hv : offer4.β = (↑(100:ℕ):ℝ)/100 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hv]; norm_num [d]
  · exact small_test (by decide +kernel)
  · exact large_test (by decide +kernel)
  · apply List.all_eq_true.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def steps5 : List Step := [⟨95700,715705916087000000,57657⟩,⟨129500,271677012638434300000,63320⟩,⟨148000,698902591234648800000,66869⟩,⟨155000,530970062909912200000,68281⟩,⟨215000,334720773586630000000,81611⟩,⟨222500,149588420879380920000,83401⟩,⟨252500,12816604961480780000,90764⟩]

theorem permit5 : Permit offer5 9 3 701736 3364922 steps5 := by
  have hv : offer5.β = (↑(50:ℕ):ℝ)/100 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hv]; norm_num [d]
  · exact small_test (by decide +kernel)
  · exact large_test (by decide +kernel)
  · apply List.all_eq_true.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def steps6 : List Step := [⟨95700,317982819221400000,99244⟩,⟨100200,1272742997389600000,99643⟩,⟨129500,1685201796939017640000,102637⟩,⟨215000,313162927236008856960,114828⟩,⟨222500,124674083576503040,116106⟩]

theorem permit6 : Permit offer6 18 7 501788 1887087 steps6 := by
  have hv : offer6.β = (↑(95:ℕ):ℝ)/100 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hv]; norm_num [d]
  · exact small_test (by decide +kernel)
  · exact large_test (by decide +kernel)
  · apply List.all_eq_true.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def steps7 : List Step := [⟨95700,1249285637058869800000,150305⟩,⟨100200,744752487751392884600,150335⟩,⟨179500,613343340216315400,151071⟩]

theorem permit7 : Permit offer7 29 12 239944 786687 steps7 := by
  have hv : offer7.β = (↑(150:ℕ):ℝ)/100 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hv]; norm_num [d]
  · exact small_test (by decide +kernel)
  · exact large_test (by decide +kernel)
  · apply List.all_eq_true.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem budget_ok : Across (budget offers) := by
  have h := (LJ.Double.next (LJ.Double.free (o:=offer0) rfl)
    (LJ.Double.next (LJ.Double.free (o:=offer1) rfl)
    (LJ.Double.next permit2.across
    (LJ.Double.next permit3.across
    (LJ.Double.next permit4.across
    (LJ.Double.next permit5.across
    (LJ.Double.next permit6.across
    (LJ.Double.next permit7.across
    LJ.Double.nil))))))))
  exact @LJ.Double.finish offers 3777415 16422469 h (by decide +kernel) (by decide +kernel)

end LJ.Price8
