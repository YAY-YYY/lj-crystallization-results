import LJ.Chart
import LJ.ActualBonds

/-! The physical lattice and the two-layer coordinate chart coincide at every site. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


def baseV (P : Plane) (m : Kind) := if m = .sq then P.point 0 1 else P.point (-1) 2
def hole₀ (P : Plane) (m : Kind) := P.point (c m) (c m)
def hole₁ (P : Plane) (m : Kind) := if m = .abc then -hole₀ P m else hole₀ P m

def upOffset (S : Stack) (m : Kind) := top S-hole₀ S.P m
def downOffset (S : Stack) (b : Bool) (m : Kind) := low S b-hole₁ S.P m

theorem up_z (S : Stack) (m : Kind) : upOffset S m 2 = S.A.g := by
  simp [upOffset,top,hole₀,Plane.point]

theorem down_z (S : Stack) (b : Bool) (m : Kind) : downOffset S b m 2 = -S.B.g := by
  unfold downOffset low hole₁
  split_ifs <;> simp [hole₀,Plane.point]

def chart (S : Stack) (b : Bool) (m : Kind) : Chart where
  U := S.P.point 1 0
  V := baseV S.P m
  T := (1/2:ℝ) • (upOffset S m - downOffset S b m)
  W := (1/2:ℝ) • (upOffset S m + downOffset S b m)
  u₀ := by simpa [Plane.point] using S.P.ap
  u₁ := by simp [Plane.point]
  u₂ := by simp [Plane.point]
  v₁ := by unfold baseV;split <;> simp [Plane.point] <;> linarith [S.P.bp]
  v₂ := by unfold baseV;split <;> simp [Plane.point]
  t₂ := by simp [up_z,down_z];linarith [S.A.low,S.B.low]

theorem chart_site (S : Stack) (b : Bool) (m : Kind) (s : Site) :
    (chart S b m).site m s = actual S b s := by
  cases m <;> ext k <;> fin_cases k <;>
    simp [chart,Chart.site,actual,upOffset,downOffset,hole₀,hole₁,baseV,Plane.point,
      x,y,i,j,shift,layer,c] <;> ring

theorem actual_length (S : Stack) (b : Bool) (m : Kind) (X L : ℝ) (s : Site) :
    lengthSq m X L ((chart S b m).strain m X L) s = ‖actual S b s‖^2 := by
  rw [← Chart.site_sq,chart_site]

theorem screen_near {S : Stack} {b : Bool} (h : Screen.Local S b) (X L : ℝ) :
    Near (kind S b) X L ((chart S b (kind S b)).strain (kind S b) X L) := by
  unfold Near
  simp_rw [actual_length]
  change (∑ s ∈ nn (kind S b), penalty (‖actual S b s‖^2)) ≤ _
  rw [actual_sum]
  exact h

end LJ.Rigid
end
