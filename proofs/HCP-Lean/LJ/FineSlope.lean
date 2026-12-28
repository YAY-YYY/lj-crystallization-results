import LJ.FineBounds
import LJ.LocalNumbers
import LJ.Panels

/-! Derivative bounds on a small interval and the sign defect at the high-precision trial point. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


def J := Icc (665/1000:ℝ) (667/1000:ℝ)

theorem J_pos {x : ℝ} (h : x ∈ J) : 0 < x := by linarith [h.1]
theorem B_J : B ∈ J := by norm_num [B,J]
structure OnJ (x : ℝ) : Prop where
  m30 : 144/10 ≤ M 3 0 x
  m60 : M 6 0 x ≤ 122/10
  m31 : M 3 1 x ≤ 77/10
  m61 : M 6 1 x ≤ 62/10
  m32 : M 3 2 x ≤ 77/10
  m62 : 6 ≤ M 6 2 x

theorem moments_J {x : ℝ} (h : x ∈ J) : OnJ x := by
  have u (j k : ℕ) (hj : 3 ≤ j) := M_anti hj k (by norm_num) h.1
  have l (j k : ℕ) (hj : 3 ≤ j) := M_anti hj k (J_pos h) h.2
  constructor
  · refine le_trans ?_ ((box (by decide) (by decide) test30).1.trans (l 3 0 (by decide)))
    norm_num [LJ.lower,LJ.upper,Exact.grid,LJ.tail,min_def]
  · refine ((u 6 0 (by decide)).trans (box (by decide) (by decide) test60).2).trans ?_
    norm_num [LJ.lower,LJ.upper,Exact.grid,LJ.tail,min_def]
  · refine ((u 3 1 (by decide)).trans (box (by decide) (by decide) test31).2).trans ?_
    norm_num [LJ.lower,LJ.upper,Exact.grid,LJ.tail,min_def]
  · refine ((u 6 1 (by decide)).trans (box (by decide) (by decide) test61).2).trans ?_
    norm_num [LJ.lower,LJ.upper,Exact.grid,LJ.tail,min_def]
  · refine ((u 3 2 (by decide)).trans (box (by decide) (by decide) test32).2).trans ?_
    norm_num [LJ.lower,LJ.upper,Exact.grid,LJ.tail,min_def]
  · refine le_trans ?_ ((box (by decide) (by decide) test62).1.trans (l 6 2 (by decide)))
    norm_num [LJ.lower,LJ.upper,Exact.grid,LJ.tail,min_def]

theorem neg_slope {x : ℝ} (h : x ∈ J) : statD x ≤ -80 := by
  have a := moments_J h
  have p := J_pos h
  have q := mul_le_mul a.m32 a.m60 (M_nn _ _ p) (by norm_num)
  have r := mul_le_mul a.m31 a.m61 (M_nn _ _ p) (by norm_num)
  have s := mul_le_mul a.m62 a.m30 (by norm_num) (M_nn _ _ p)
  unfold statD
  linarith only [q,r,s]

theorem Values.small (a : Values) : |stat B| ≤ 1/10^9 := by
  rw [stat,abs_le]
  have t := M_nn 6 1 B_pos
  have e := M_nn 3 1 B_pos
  have l := mul_le_mul a.m61.1 a.m30.1 (by norm_num) t
  have r := mul_le_mul a.m31.1 a.m60.1 (by norm_num) e
  have u := mul_le_mul a.m61.2 a.m30.2 (M_nn _ _ B_pos) (by norm_num)
  have w := mul_le_mul a.m31.2 a.m60.2 (M_nn _ _ B_pos) (by norm_num)
  constructor <;> linarith only [l,r,u,w]

end LJ.Ewald
end
