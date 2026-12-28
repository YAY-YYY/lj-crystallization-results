import LJ.ScreenProof
import LJ.PlaneLimit

/-! Transporting certified side bounds to unbounded gaps and all possible planes. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

open Theta

structure Covered : Prop where
  first : Certified 28 (root 793881 990000)
  middle : Certified 19 (root 990000 1040000)
  rest : Certified 0 (root 1040000 1288225)

variable {P : Plane} {A : Cap} {m : ℕ}

theorem bill_eq (P : Plane) (A : Cap) (m : ℕ) :
    bill m (vh A) (delta (clipped P A)) =
      π/P.area * (shape m (2*clip A)+tailC m*cTail/clip A^4) := by
  have h : delta (clipped P A)/G = P.area^2 := by
    rw [delta,clipped,area_eq]
    have := gp
    field_simp
    ring
  have e : vh A/G = clip A^2 := by rw [vh,mul_div_cancel_left₀ _ gp.ne']
  rw [bill,h,Real.sqrt_sq P.area_pos.le,temp,e,Real.sqrt_sq (clip_pos A).le,← pow_mul]
  norm_num
  ring

theorem bill_far (r : Rule P (shape m) (tailC m)) (A : Cap) :
    P.far (shape m) (tailC m) A ≤ bill m (vh A) (delta (clipped P A)) := by
  rw [bill_eq,Plane.far]
  have h : clip A ≤ A.g := min_le_left _ _
  apply mul_le_mul_of_nonneg_left _ (div_pos pi_pos P.area_pos).le
  apply add_le_add
  · exact rule_anti r (by unfold heightMin; linarith [clip_low A]) (by linarith)
  · exact div_le_div_of_nonneg_left (mul_nonneg r.positive (by norm_num [cTail]))
      (pow_pos (clip_pos A) _) (pow_le_pow_left₀ (clip_pos A).le h _)

theorem side_screen {l t : ℕ} (c : Certified m (root l t)) (hl : 0 < l)
    (r : Rule P (shape m) (tailC m)) (y : Within l t (G*P.Y))
    (b : Clear P A) (f : P.Fits A) :
    OutsideOrClose (clipped P A) (P.side (shape m) (tailC m) A) := by
  have z : Positive (root l t) := ⟨by norm_num [root],hl,by norm_num [root],by norm_num [root],by norm_num [root]⟩
  apply (c.sound r (param_valid P A b) (initial P A b y) z (len_min b)).mono
  exact sub_le_sub (plane_lower P A f) (bill_far r A)

theorem estimate {q : ℝ} (P : Plane) (e : P.Y ≤ q) :
    Theta.coeff P.a+Theta.coeff P.b ≤ 2*(2832/1000000)*q^3 := by
  have s : P.a^2 ≤ q := P.sorted.trans e
  have t : P.b^2 ≤ q := le_trans (le_add_of_nonneg_left (sq_nonneg P.c)) e
  have b1 := pow_le_pow_left₀ (sq_nonneg _) s 3
  have b2 := pow_le_pow_left₀ (sq_nonneg _) t 3
  unfold Theta.coeff
  linarith only [b1,b2]

theorem Covered.plane (c : Covered) (P : Plane) :
    ∃ m : ℕ, Rule P (shape m) (tailC m) ∧
      ∀ A : Cap, Clear P A → P.Fits A →
        OutsideOrClose (clipped P A) (P.side (shape m) (tailC m) A) := by
  have ymin : 793881 ≤ (G:ℝ)*P.Y := by
    norm_num [G,Plane.Y]
    nlinarith [P.sorted,P.al]
  have ymax : (G:ℝ)*P.Y ≤ 1288225 := by
    norm_num [G,Plane.Y]
    linarith [P.bh]
  rcases le_total ((G:ℝ)*P.Y) 990000 with h|h
  · have k : P.Y ≤ 99/100 := by norm_num [G] at h; linarith
    have r : Rule P (shape 28) (tailC 28) := by
      apply fine_rule (d:=28/10000) _ (by norm_num)
      linarith [estimate P k]
    exact ⟨28,r,fun _ => side_screen c.first (by decide) r
      (by norm_num [Within]; exact ⟨ymin,h⟩)⟩
  rcases le_total ((G:ℝ)*P.Y) 1040000 with h'|h'
  · have k : P.Y ≤ 104/100 := by norm_num [G] at h'; linarith
    have r : Rule P (shape 19) (tailC 19) := by
      apply fine_rule (d:=19/10000) _ (by norm_num)
      linarith [estimate P k]
    exact ⟨19,r,fun _ => side_screen c.middle (by decide) r
      (by norm_num [Within]; exact ⟨h,h'⟩)⟩
  have r : Rule P (shape 0) (tailC 0) := rough_rule P
  exact ⟨0,r,fun _ => side_screen c.rest (by decide) r
    (by norm_num [Within]; exact ⟨h',ymax⟩)⟩

end LJ.Screen
end
