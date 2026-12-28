import LJ.Edge.Height
import LJ.Edge.Circle
import LJ.Edge.Slope

/-! Symmetric supporting affine function for an arc price. -/
noncomputable section
namespace LJ.Edge.Tensor
open Real LJ.Stability.Bond

def base (a b x y z : ℝ) := 1 - 2*((1-a)*y + a*z - a*(1-a)*x + b^2)/d^2

def lineArc (a b : ℝ) (j v : ℕ) (x y z r : ℝ) :=
  Slope.frac j * base a b x y z + (Slope.rate v * 4*b/d^2)*r

def twoArcs (a b : ℝ) (j v k w : ℕ) (x y z r : ℝ) :=
  (lineArc a b j v x y z r + lineArc (1-a) b k w x y z r)/2

theorem price_pos (a b r s w : ℝ) : 0 ≤ price a b r s w :=
  div_nonneg (add_nonneg (P_nonneg _ _ _ _ _) (P_nonneg _ _ _ _ _)) (by norm_num)

theorem rho_swap (r s w : ℝ) (hr : 0 < r^2) : rho r s w = rho r w s := by
  unfold rho
  congr 1
  have hn : r ≠ 0 := fun h => by simp [h] at hr
  field_simp
  ring

theorem arc_le {j v : ℕ} (hc : Slope.check j v = true) {b : ℝ} (hb : 0 ≤ b)
    (a r s w : ℝ) :
    lineArc a b j v (r^2) (s^2) (w^2) (rho r s w) ≤ P a b r s w := by
  obtain ⟨lo,hi,_,hm⟩ := Slope.sound hc
  have ht : π * Slope.frac j ∈ Set.Icc (0:ℝ) π :=
    ⟨by positivity,mul_le_of_le_one_right pi_pos.le hi⟩
  have hn : 0 ≤ k b r s w := by unfold k rho; positivity
  apply le_trans _ (P_lower a b r s w ht)
  have hh := mul_le_mul_of_nonneg_right hm hn
  rw [add_div]
  have he : h a b r s w * (π * Slope.frac j) / π =
      Slope.frac j * base a b (r^2) (s^2) (w^2) := by
    unfold h base
    have hp := pi_pos
    field_simp
    ring
  rw [he]
  unfold lineArc
  apply add_le_add le_rfl
  calc
    _ = Slope.rate v * k b r s w := by unfold k; ring
    _ ≤ _ := hh.trans_eq (by ring)

theorem swap_P (a b r s w : ℝ) (hr : 0 < r^2) :
    P (1-a) b r s w = P a b r w s := by
  have hh : h (1-a) b r s w = h a b r w s := by unfold h; ring
  unfold P k
  rw [hh,rho_swap _ _ _ hr]

theorem two_le {j v l m : ℕ} (hj : Slope.check j v = true) (hl : Slope.check l m = true)
    {b : ℝ} (hb : 0 ≤ b) (a r s w : ℝ) (hr : 0 < r^2) {t : ℝ}
    (ht : (b=0 ∨ (v=0 ∧ m=0)) ∨ t ≤ rho r s w) :
    twoArcs a b j v l m (r^2) (s^2) (w^2) t ≤ price a b r s w := by
  unfold twoArcs price
  rw [← swap_P a b r s w hr]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ (add_le_add (arc_le hj hb a r s w) (arc_le hl hb (1-a) r s w))
  unfold lineArc
  rcases ht with (h|⟨h,u⟩)|ht
  · simp [h]
  · simp [h,u,Slope.rate]
  · have hv := (Slope.sound hj).2.2.1
    have hm := (Slope.sound hl).2.2.1
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))

theorem Average.arcs (A : Average) (a b : ℝ) (j v k w : ℕ)
    (X Y Z R : Key → ℝ) :
    A.val (fun i => twoArcs a b j v k w (X i) (Y i) (Z i) (R i)) =
      twoArcs a b j v k w (A.val X) (A.val Y) (A.val Z) (A.val R) := by
  unfold twoArcs lineArc base
  simp only [A.add,A.sub,A.div,A.scale,A.const]

end LJ.Edge.Tensor
end
