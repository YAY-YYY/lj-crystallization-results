import LJ.Orient
import LJ.Neighbors

/-! The finite screen quantity is exactly the sum of twelve squared errors in the new labels. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open Screen Finset

def penalty (r : ℝ) := (r-943/1000)^2

theorem defect_eq (P : Plane) (A : Cap) (b : Bool) :
    Defect P A b = penalty P.X + penalty P.Y + penalty (q1 P A A.g 0 0) +
      penalty (q1 P A A.g 1 0) + penalty (q1 P A A.g 0 1) +
      penalty (if b then q1 P A A.g 1 1 else q0 P 1 (-1)) := by
  rw [Defect,debt,W_eq,Z_eq]
  cases b <;> simp [params,penalty,mul_div_cancel_left₀ _ gp.ne']

theorem actual_center (S : Stack) (b : Bool) (i j : ℤ) :
    ‖actual S b (false,i,j,0)‖^2 = q0 S.P i j := by
  rw [xyz_sq]
  simp [actual,Plane.point,q0,Plane.loc,flag]

theorem actual_above (S : Stack) (b : Bool) (i j : ℤ) :
    ‖actual S b (true,i,j,0)‖^2 = q1 S.P S.A S.A.g (-i) (-j) := by
  rw [xyz_sq]
  simp [actual,Plane.point,q1,Plane.loc,flag,top]
  ring

theorem actual_below (S : Stack) (b : Bool) (i j : ℤ) :
    ‖actual S b (true,i,j,-1)‖^2 = if S.A.flip = S.B.flip then
      q1 S.P S.B S.B.g (-i) (-j)
    else q1 S.P S.B S.B.g (i+extra S b) (j+extra S b) := by
  rw [xyz_sq]
  by_cases h : S.A.flip = S.B.flip <;>
    simp [actual,Plane.point,q1,Plane.loc,flag,low,h] <;> ring

theorem pmX (P : Plane) : q0 P 1 0 = P.X := by simp [q0,Plane.loc,Plane.X]
theorem pmY (P : Plane) : q0 P 0 1 = P.Y := by simp [q0,Plane.loc,Plane.Y]
theorem nmX (P : Plane) : q0 P (-1) 0 = P.X := by simp [q0,Plane.loc,Plane.X]
theorem nmY (P : Plane) : q0 P 0 (-1) = P.Y := by simp [q0,Plane.loc,Plane.Y]
theorem nmZ (P : Plane) : q0 P (-1) 1 = q0 P 1 (-1) := by simp [q0,Plane.loc];ring

theorem actual_sum (S : Stack) (b : Bool) :
    (∑ s ∈ nn (kind S b), penalty (‖actual S b s‖^2)) =
       Defect S.P S.A b + Defect S.P S.B b := by
  rw [nn,List.sum_toFinset _ (nodup _),defect_eq,defect_eq]
  cases b <;> by_cases h : S.A.flip = S.B.flip <;>
    simp [kind,h,bonds,center,above,below,actual_above,actual_below,actual_center,extra,
      pmX,pmY,nmX,nmY,nmZ,-Prod.mk_zero_zero] <;> ring

end LJ.Rigid
end
