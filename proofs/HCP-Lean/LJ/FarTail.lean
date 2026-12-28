import LJ.FarConvex

/-! The fourth-power tail and explicit costs for all layers beyond the first. -/
noncomputable section
namespace LJ.Theta
open Real Finset Set

def residual4 (x : ℝ) := 8/(3*(2*x-1)^3)

theorem residual4_step {x : ℝ} (hx : 3 ≤ x) :
    1/x^4 + residual4 (x+1) ≤ residual4 x := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < 2*x-1 := by linarith
  have h₃ : 0 < 2*(x+1)-1 := by linarith
  unfold residual4
  rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hx 2,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hx 2) (sq_nonneg x)]

def cTail : ℝ := 19824/1000000

theorem tail4 (m : ℕ) : (∑ j ∈ range m, 1/((j:ℝ)+3)^4) ≤ cTail := by
  have base : (∑ j ∈ range 10, 1/((j:ℝ)+3)^4) + residual4 13 ≤ cTail := by
    norm_num [sum_range_succ,residual4,cTail]
  rcases le_total m 10 with h|h
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (by intros;positivity : ∀ j ∈ range 10, j ∉ range m → 0 ≤ 1/((j:ℝ)+3)^4)).trans
      ((le_add_of_nonneg_right (by unfold residual4;norm_num)).trans base)
  suffices ∑ j ∈ range m, 1/((j:ℝ)+3)^4 + residual4 (m+3) ≤ cTail by
    have e : (0:ℝ) < 2*((m:ℝ)+3)-1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (le_add_of_nonneg_right (by unfold residual4;positivity)).trans this
  induction m,h using Nat.le_induction with
  | base => simpa only [Nat.cast_ofNat,show (10:ℝ)+3=13 by norm_num] using base
  | succ n _ ih =>
    rw [sum_range_succ]
    push_cast
    rw [show (n:ℝ)+1+3=n+3+1 by ring]
    linarith [residual4_step (show 3 ≤ (n:ℝ)+3 by simp)]

structure Rule (P : Plane) (f : ℝ → ℝ) (c : ℝ) : Prop where
  positive : 0 ≤ c
  valid : Valid P f
  convex : ConvexOn ℝ (Ici heightMin) f
  tail : ∀ z : ℝ, 1146/1000 ≤ z → f z ≤ c/z^4

theorem rough_rule (P : Plane) : Rule P rough (1021/1000) where
  positive := by norm_num
  valid := valid_rough P
  convex := rough_convex
  tail := by
    intro z _
    have he (T : ℝ) (ht : 0 < T) : cut T z ≤ 1/z^4 :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    unfold rough
    have eq : (1021:ℝ)/1000/z^4 = 1021/1000*(1/z^4) := by ring
    rw [eq]
    linarith [he (22/5) (by norm_num),he 5 (by norm_num)]

theorem fine_rule (P : Plane) {d : ℝ} (hd : 0 ≤ d)
    (h : coeff P.a + coeff P.b + d ≤ 1/120) : Rule P (fine d) 1 where
  positive := by norm_num
  valid := valid_fine P hd h
  convex := fine_convex d
  tail := by
    intro z hz
    have hp : 0 < z := by linarith
    have hu : d ≤ 1/120 := by
      have e (v : ℝ) : 0 ≤ coeff v := by unfold coeff;positivity
      linarith [e P.a,e P.b]
    have he : 1260*d ≤ 24*z^6 := by
      linarith [pow_le_pow_left₀ (by norm_num) hz 6]
    have e : 1260*d^2/z^16 ≤ 24*d/z^10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      convert mul_le_mul_of_nonneg_right he (show 0 ≤ d*z^10 by positivity) using 1 <;> ring
    unfold fine
    linarith

end LJ.Theta
end
