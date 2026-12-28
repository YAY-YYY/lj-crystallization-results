import LJ.Edge.Average

/-! The squared distance to an edge is a concave function of the three
squared side lengths. The second rule works even at non-geometric vertices. -/
noncomputable section
namespace LJ.Edge.Tensor
open Real

def alt (x y z : ℝ) := y - (x+y-z)^2/(4*x)
def tang (w x y z : ℝ) := y - w*(x+y-z)/2 + w^2*x/4

theorem alt_le_tang (w x y z : ℝ) (hx : 0 < x) : alt x y z ≤ tang w x y z := by
  rw [← sub_nonneg]
  have he : tang w x y z - alt x y z = ((x+y-z)-w*x)^2/(4*x) := by
    unfold alt tang
    field_simp
    ring
  rw [he]
  positivity

theorem alt_eq (x y z : ℝ) (hx : 0 < x) : tang ((x+y-z)/x) x y z = alt x y z := by
  unfold alt tang
  field_simp
  ring

theorem rooted {t u : ℝ} (ht : 0 < t) (hu : u ≤ t^2) : u ≤ sqrt u*t := by
  rcases le_total u 0 with h|h
  · exact h.trans (by positivity)
  have h1 := (sqrt_le_iff.mpr ⟨ht.le,hu⟩)
  calc
    u = sqrt u * sqrt u := (mul_self_sqrt h).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

namespace Average
variable (A : Average) {X Y Z R : Key → ℝ}

theorem tang_val (w : ℝ) :
    A.val (fun i => tang w (X i) (Y i) (Z i)) = tang w (A.val X) (A.val Y) (A.val Z) := by
  unfold tang
  simp only [A.add,A.sub,A.div,A.scale]

theorem alt_val (hx : 0 < A.val X) (hp : ∀ i, 0 < X i) :
    A.val (fun i => alt (X i) (Y i) (Z i)) ≤ alt (A.val X) (A.val Y) (A.val Z) := by
  rw [← alt_eq _ _ _ hx,← A.tang_val]
  exact A.mono fun i => alt_le_tang _ _ _ _ (hp i)

theorem root_val (hx : 0 < A.val X) (hp : ∀ i, 0 < X i)
    (hr : ∀ i, (R i)^2 ≤ alt (X i) (Y i) (Z i)) :
    A.val R ≤ sqrt (alt (A.val X) (A.val Y) (A.val Z)) :=
  le_sqrt_of_sq_le ((A.sq R).trans ((A.mono hr).trans (A.alt_val hx hp)))

theorem signed_val {t : ℝ} (hx : 0 < A.val X) (hp : ∀ i, 0 < X i)
    (ht : 0 < t) (hy : ∀ i, Y i ≤ t^2) (hr : ∀ i, R i*t ≤ alt (X i) (Y i) (Z i)) :
    A.val R ≤ sqrt (alt (A.val X) (A.val Y) (A.val Z)) := by
  apply le_of_mul_le_mul_right _ ht
  rw [← A.right]
  refine (A.mono hr).trans ((A.alt_val hx hp).trans (rooted ht ?_))
  exact (sub_le_self _ (by positivity)).trans (A.le hy)
end Average

end LJ.Edge.Tensor
end
