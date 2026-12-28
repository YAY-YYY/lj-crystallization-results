import LJ.Period

/-! Canonical representatives of the two neighboring cosets. -/
noncomputable section
namespace LJ

def sgn (r : Bool) : ℝ := if r then -1 else 1
@[simp] theorem sgn_sq (r : Bool) : sgn r ^ 2 = 1 := by cases r <;> norm_num [sgn]
@[simp] theorem sgn_mul (r : Bool) (x : ℝ) : sgn r * (sgn r*x) = x := by
  rw [← mul_assoc,← sq,sgn_sq,one_mul]

/-- Horizontal location in one elementary triangle, and the sign of the chosen hole. -/
structure Cap where
  x : ℝ
  y : ℝ
  g : ℝ
  flip : Bool
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  tri : x+y ≤ 1
  low : 382/1000 < g

namespace Cap
variable (A : Cap) (P : Plane)

def X := P.a*A.x + P.c*A.y
def Y := P.b*A.y
def vec (side : Bool) := xyz (sgn A.flip*A.X P) (sgn A.flip*A.Y P) (sgn side*A.g)
theorem gp : 0 < A.g := by linarith [A.low]
@[simp] theorem vec_z (r : Bool) : A.vec P r 2 = sgn r*A.g := rfl

end Cap

theorem trim_triangle (x y : ℝ) :
    ∃ (i j : ℤ) (r : Bool) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧
      x-i = sgn r*u ∧ y-j = sgn r*v := by
  obtain ⟨i,hi,hi'⟩ := Frame.divide x (show (0:ℝ) < 1 by norm_num)
  obtain ⟨j,hj,hj'⟩ := Frame.divide y (show (0:ℝ) < 1 by norm_num)
  simp only [mul_one] at hi hi' hj hj'
  rcases le_total (x-i+(y-j)) 1 with h|h
  · exact ⟨i,j,false,x-i,y-j,hi,hj,h,by simp [sgn],by simp [sgn]⟩
  exact ⟨i+1,j+1,true,i+1-x,j+1-y,by linarith,by linarith,by linarith,
    by simp [sgn],by simp [sgn]⟩

namespace Frame
variable {C : Cell} (F : Frame C)

def cross (t : Z3) : E := F.L t + F.G C.d

theorem cross_eq (t : Z3) : F.cross t = F.G (C.pt (true,t)) := by
  rw [Cell.pt_true,map_add];rfl

theorem gap (t : Z3) : (382/1000:ℝ)^2 < (F.cross t 2)^2 := by
  obtain ⟨i,j,he⟩ := F.close (F.cross t)
  have e : F.cross t - F.L (F.ij i j) = F.cross (t-F.ij i j) := by
    simp only [cross,map_sub];abel
  rw [e,cross_eq,F.G.norm_map] at he
  have h := F.packed.sep (Cell.true_ne (t-F.ij i j))
  unfold Cell.radius at h
  nlinarith

theorem corner (t : Z3) (r : Bool) (h : 0 ≤ sgn r * F.cross t 2) :
    ∃ (A : Cap) (i j : ℤ), F.cross (t-F.ij i j) = A.vec F.P r := by
  let w := F.cross t
  let y := w 1/F.P.b
  let x := (w 0-F.P.c*y)/F.P.a
  have hx : w 0 = F.P.a*x+F.P.c*y := by
    unfold x;rw [mul_div_cancel₀ _ F.P.ap.ne'];ring
  have hy : w 1 = F.P.b*y := (mul_div_cancel₀ _ F.P.bp.ne').symm
  obtain ⟨i,j,f,u,v,hu,hv,hs,h₁,h₂⟩ := trim_triangle x y
  have hl : 382/1000 < sgn r * w 2 := by
    have e : (sgn r * w 2)^2 = (w 2)^2 := by rw [mul_pow,sgn_sq,one_mul]
    change 0 ≤ sgn r * w 2 at h
    have h' : (382/1000:ℝ)^2 < (w 2)^2 := F.gap t
    nlinarith
  refine ⟨⟨u,v,sgn r * w 2,f,hu,hv,hs,hl⟩,i,j,?_⟩
  have e : F.cross (t-F.ij i j) = w-F.L (F.ij i j) := by
    simp only [w,cross,map_sub];abel
  rw [e,L_ij]
  ext k
  fin_cases k <;> simp [Cap.vec,Cap.X,Cap.Y]
  · rw [hx,sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂];ring
  rw [hy,sub_eq_iff_eq_add.mp h₂];ring

end Frame
end LJ
end
