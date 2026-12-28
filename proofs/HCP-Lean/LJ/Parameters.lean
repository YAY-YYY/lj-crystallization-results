import LJ.Contacts
import LJ.AreaBox

/-! From a reduced plane and one adjacent layer to the six coordinates of the screen. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

def params (P : Plane) (A : Cap) (g : ℝ) : R6 :=
  ⟨G*P.X,G*P.Y,G*q1 P A g 0 0,G*q1 P A g 1 0,G*q1 P A g 0 1,G*(2*P.D)⟩

def vh (A : Cap) := (G:ℝ)*clip A^2
def clipped (P : Plane) (A : Cap) := params P A (clip A)

variable (P : Plane) (A : Cap)

theorem Z_eq (g : ℝ) : Z (params P A g) = G*q0 P 1 (-1) := by
  simp [Z,params,q0,Plane.loc,Plane.X,Plane.Y,Plane.D]
  ring

theorem W_eq (g : ℝ) : W (params P A g) = G*q1 P A g 1 1 := by
  simp [W,params,q1,Plane.loc,Plane.D]
  ring

theorem area_eq (g : ℝ) : area4 (params P A g) = 4*(G:ℝ)^2*P.area^2 := by
  simp [area4,params,Plane.X,Plane.Y,Plane.D,Plane.area]
  ring

theorem lam_eq (g : ℝ) : lam (params P A g) = P.a^2-P.c^2 := by
  simp only [lam,params,Plane.X,Plane.D]
  have h := P.ap
  have s := gp
  field_simp
  ring

theorem param_valid (h : Clear P A) : Valid (clipped P A) (vh A) A.x A.y := by
  have hg := clip_low A
  have gg : clip A ≤ 1 := min_le_right _ _
  have g := gp
  have cmp (i j : ℤ) : vh A ≤ (G:ℝ)*q1 P A (clip A) i j :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (P.loc_nonneg _ _ i j)) g.le
  refine ⟨?_,?_,?_,?_,?_,?_,?_,cmp _ _,cmp _ _,cmp _ _,A.x0,A.y0,A.tri,?_,?_,?_⟩
  · norm_num [clipped,params,Plane.X,G]
    nlinarith [P.al]
  · exact mul_le_mul_of_nonneg_left P.sorted g.le
  · exact mul_nonneg g.le (mul_nonneg (by norm_num) (mul_nonneg P.ap.le P.cl))
  · apply mul_le_mul_of_nonneg_left _ g.le
    unfold Plane.X Plane.D
    nlinarith [P.ap,P.ch]
  · rw [clipped,W_eq]
    norm_num [G]
    linarith [h.clipped 1 1]
  · norm_num [vh,G]; nlinarith
  · unfold vh; nlinarith [mul_le_mul_of_nonneg_left (show clip A^2 ≤ 1 by nlinarith) g.le]
  all_goals
    simp [clipped,params,trialH,vh,q1,Plane.loc,Plane.X,Plane.Y,Plane.D,Cap.X,Cap.Y]
    ring

theorem cap_norm : P.loc (-A.X P) (-A.Y P) 0 0 ≤ P.Y := by
  have h := P.sorted
  have x := A.x0
  have y := A.y0
  have g := A.tri
  have ha := P.ap
  have hc := P.ch
  have k : 2*P.a*P.c ≤ 2*(P.c^2+P.b^2) := by nlinarith
  calc
    _ = P.a^2*A.x^2+(P.c^2+P.b^2)*A.y^2+2*P.a*P.c*(A.x*A.y) := by
      simp [Plane.loc,Cap.X,Cap.Y]
      ring
    _ ≤ (P.c^2+P.b^2)*(A.x+A.y)^2 := by
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg A.x),
        mul_le_mul_of_nonneg_right k (mul_nonneg x y)]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by nlinarith)

theorem initial (h : Clear P A) {l r : ℕ} (y : Within l r ((clipped P A).y)) :
    Inside (root l r) (clipped P A) := by
  have a := param_valid P A h
  have b := a.distances
  have e : (clipped P A).x ≤ 1166400 := by
    norm_num [clipped,params,G,Plane.X]; nlinarith [P.ah,P.ap]
  have f : (clipped P A).y ≤ 1288225 := by
    norm_num [clipped,params,G,Plane.Y]; linarith [P.bh]
  have t : (clipped P A).j ≤ 2288225 := by
    have u : clip A^2 ≤ 1 := by nlinarith [clip_low A,show clip A ≤ 1 from min_le_right _ _]
    have v := cap_norm P A
    unfold Plane.Y at v
    norm_num [clipped,params,q1,G]
    linarith [P.bh]
  have nn : q1 P A (clip A) 0 1 ≤ P.X + P.Y + 1 := by
    have x := A.x0
    have y := A.y0
    have tr := A.tri
    have hp := P.ap
    have hc := P.cl
    have u : clip A^2 ≤ 1 := by nlinarith [clip_low A,show clip A ≤ 1 from min_le_right _ _]
    have b1 := mul_le_mul_of_nonneg_left (show A.x^2 ≤ 1 by nlinarith) (sq_nonneg P.a)
    have b2 := mul_le_mul_of_nonneg_left (show (1-A.y)^2 ≤ 1 by nlinarith)
      (add_nonneg (sq_nonneg P.b) (sq_nonneg P.c))
    have b3 := mul_nonneg (mul_nonneg hp.le hc) (mul_nonneg x (show 0 ≤ 1-A.y by linarith))
    simp only [q1,Plane.loc,Plane.X,Plane.Y,Cap.X,Cap.Y,Int.cast_zero,Int.cast_one]
    linarith only [b1,b2,b3,u]
  have nmax : (clipped P A).n ≤ 3455000 := by
    change (G:ℝ)*q1 P A (clip A) 0 1 ≤ _
    change (G:ℝ)*P.X ≤ _ at e
    change (G:ℝ)*P.Y ≤ _ at f
    norm_num [G] at e f ⊢
    linarith
  have z (i j : ℤ) : 760384 ≤ (G:ℝ)*q1 P A (clip A) i j := by
    norm_num [G]; linarith [h.clipped i j]
  refine ⟨⟨?_,?_⟩,y,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp only [root,Nat.cast_ofNat,Nat.cast_zero]
  · exact a.xl
  · exact e
  · exact z 0 0
  · linarith
  · exact z 1 0
  · linarith [b.2.1]
  · exact z 0 1
  · exact nmax
  · exact a.dl
  · exact a.dx.trans e

end LJ.Screen
end
