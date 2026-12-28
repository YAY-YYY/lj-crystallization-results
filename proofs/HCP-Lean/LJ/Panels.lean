import LJ.Axial
import LJ.Enclosure

/-! Closed-panel tests using only monotonicity and rational end points. -/
noncomputable section
namespace LJ

def lower (n : ℕ) := (n:ℝ) / Exact.grid
def upper (p j k n : ℕ) := ((n:ℝ) + 6750) / Exact.grid +
  tail 7 j k (p/1000:ℝ) (min (3/5) (3*(p/1000:ℝ)))

theorem box {p j k n : ℕ} (hp : 0 < p) (hj : 3 ≤ j)
    (e : Exact.units 7 1000 p j k = n) :
    lower n ≤ M j k (p/1000:ℝ) ∧ M j k (p/1000:ℝ) ≤ upper p j k n := by
  have hc : 0 < min (3/5:ℝ) (3*(p/1000:ℝ)) := by positivity
  have h := Exact.bound (by decide) hp hj (by decide) hc (min_le_left _ _) (min_le_right _ _) e
  simpa only [lower, upper, Nat.cast_ofNat, show (2*(2*7+1)^3:ℕ) = 6750 by decide] using h

private theorem upM {j : ℕ} {k : ℕ} {b x A : ℝ} (hj : 3 ≤ j) (hb : 0 < b) (h : b ≤ x)
    (ha : M j k b ≤ A) : M j k x ≤ A := (M_anti hj k hb h).trans ha
private theorem loM {j : ℕ} {k : ℕ} {b x A : ℝ} (hj : 3 ≤ j) (hx : 0 < x) (h : x ≤ b)
    (ha : A ≤ M j k b) : A ≤ M j k x := ha.trans (M_anti hj k hx h)

theorem energy_panel {l r a b : ℝ} (hl : 0 < l) (ha : M 3 0 l ≤ a) (hb : b ≤ M 6 0 r)
    (h : a^2 < 2*(171/20)*b) : On (fun x => -(171/20) < axial x) l r := by
  intro x hx
  have xp := hl.trans_le hx.1
  rw [axial_gt_iff xp]
  exact lt_of_le_of_lt
    (pow_le_pow_left₀ (M_nn _ _ xp) (upM le_rfl hl hx.1 ha) 2)
    (h.trans_le (mul_le_mul_of_nonneg_left (loM (by decide) xp hx.2 hb) (by norm_num)))

theorem trial_panel {x a b : ℝ} (hx : 0 < x) (ha : a ≤ M 3 0 x) (hb : M 6 0 x ≤ b)
    (ha' : 0 ≤ a) (h : 2*(171/20)*b < a^2) : axial x < -(171/20) := by
  rw [axial_lt_iff hx]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num))
    (h.trans_le (pow_le_pow_left₀ ha' ha _))

theorem positive_panel {l a b u v : ℝ} (hl : 0 < l) (ha : a ≤ M 3 0 l) (hb : M 6 0 l ≤ b)
    (hu : M 3 1 l ≤ u) (hv : v ≤ M 6 1 l) (ha' : 0 ≤ a) (h : u*b < v*a) : 0 < stat l := by
  rw [stat, sub_pos]
  exact (mul_le_mul hu hb (M_nn _ _ hl) ((M_nn _ _ hl).trans hu)).trans_lt
    (h.trans_le (mul_le_mul hv ha ha' (M_nn _ _ hl)))

theorem negative_panel {l r a b u v : ℝ} (hl : 0 < l) (ha : M 3 0 l ≤ a) (hb : b ≤ M 6 0 r)
    (hu : u ≤ M 3 1 r) (hv : M 6 1 l ≤ v) (hb' : 0 ≤ b) (h : v*a < u*b) :
    On (fun x => stat x < 0) l r := by
  intro x hx
  have xp := hl.trans_le hx.1
  rw [stat, sub_neg]
  exact (mul_le_mul (upM (by decide) hl hx.1 hv) (upM le_rfl hl hx.1 ha)
    (M_nn _ _ xp) ((M_nn _ _ hl).trans hv)).trans_lt
    (h.trans_le (mul_le_mul (loM le_rfl xp hx.2 hu) (loM (by decide) xp hx.2 hb) hb' (M_nn _ _ xp)))

theorem slope_panel {l r a b u v w z : ℝ} (hl : 0 < l)
    (ha : a ≤ M 3 0 r) (hb : M 6 0 l ≤ b) (hu : M 3 1 l ≤ u) (hv : M 6 1 l ≤ v)
    (hw : M 3 2 l ≤ w) (hz : z ≤ M 6 2 r) (ha' : 0 ≤ a)
    (h : 4*w*b + 3*u*v < 7*z*a) : On (fun x => statD x < 0) l r := by
  intro x hx
  have xp := hl.trans_le hx.1
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left (upM le_rfl hl hx.1 hw)
    (by norm_num : (0:ℝ) ≤ 4)) (upM (by decide) hl hx.1 hb) (M_nn _ _ xp)
    (mul_nonneg (by norm_num) ((M_nn _ _ hl).trans hw))
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (upM le_rfl hl hx.1 hu)
    (by norm_num : (0:ℝ) ≤ 3)) (upM (by decide) hl hx.1 hv) (M_nn _ _ xp)
    (mul_nonneg (by norm_num) ((M_nn _ _ hl).trans hu))
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left (loM (by decide) xp hx.2 hz)
    (by norm_num : (0:ℝ) ≤ 7)) (loM le_rfl xp hx.2 ha) ha'
    (mul_nonneg (by norm_num) (M_nn _ _ xp))
  unfold statD
  linarith only [h₁,h₂,h₃,h]

end LJ
end
