import LJ.HCP
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv

/-! Differentiating the axial lattice sums. All bounds hold for arbitrary positive b. -/
noncomputable section
namespace LJ
open Set

def weight (j k : ℕ) (b : ℝ) (s : Site) := vert s ^ k / q b s ^ (j + k)
def M (j k : ℕ) (b : ℝ) := ∑' s, weight j k b s

theorem q_le (s : Site) {b d : ℝ} (h : b ≤ d) : q b s ≤ q d s :=
  add_le_add_left (mul_le_mul_of_nonneg_right h (vert_nn s)) _

theorem q_nn (s : Site) {b : ℝ} (h : 0 ≤ b) : 0 ≤ q b s :=
  add_nonneg (horiz_nn s) (mul_nonneg h (vert_nn s))

@[simp] theorem weight_origin {j : ℕ} (hj : 0 < j) (k : ℕ) (b : ℝ) :
    weight j k b origin = 0 := by
  rw [weight, q_origin, zero_pow (by omega : j+k ≠ 0), div_zero]

theorem weight_nn (j k : ℕ) {b : ℝ} (hb : 0 < b) (s : Site) :
    0 ≤ weight j k b s := div_nonneg (pow_nonneg (vert_nn s) _) (pow_nonneg (q_nn s hb.le) _)

theorem weight_anti {j : ℕ} (hj : 0 < j) (k : ℕ) {b d : ℝ} (hb : 0 < b)
    (h : b ≤ d) (s : Site) : weight j k d s ≤ weight j k b s := by
  by_cases e : s = origin
  · subst s; simp [weight_origin hj]
  exact div_le_div_of_nonneg_left (pow_nonneg (vert_nn s) _) (pow_pos (q_pos hb e) _)
    (pow_le_pow_left₀ (q_nn s hb.le) (q_le s h) _)

theorem weight_bound {j : ℕ} (hj : 0 < j) (k : ℕ) {b : ℝ} (hb : 0 < b) (s : Site) :
    weight j k b s ≤ 1 / q b s ^ j / b^k := by
  by_cases e : s = origin
  · subst s; simp [weight_origin hj, hj.ne']
  have hq := q_pos hb e
  rw [weight, pow_add, ← div_mul_eq_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (vert s * b)^k ≤ q b s ^ k :=
    pow_le_pow_left₀ (mul_nonneg (vert_nn _) hb.le) (by unfold q; nlinarith [horiz_nn s]) _
  rw [mul_pow] at h
  nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hq.le j)]

theorem weight_sum {j : ℕ} (hj : 3 ≤ j) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Summable (weight j k b) := by
  have ht := ((hcp (height ⟨b,hb⟩)).summable (p := 2*j) (by omega)).div_const (b^k)
  refine Summable.of_nonneg_of_le (weight_nn _ _ hb) (fun s => ?_) ht
  rw [hcp_term, height_sq]
  exact weight_bound (by omega) k hb s

theorem M_anti {j : ℕ} (hj : 3 ≤ j) (k : ℕ) {b d : ℝ} (hb : 0 < b)
    (h : b ≤ d) : M j k d ≤ M j k b :=
  (weight_sum hj k (hb.trans_le h)).tsum_le_tsum (weight_anti (by omega) k hb h)
    (weight_sum hj k hb)

theorem M_nn (j k : ℕ) {b : ℝ} (hb : 0 < b) : 0 ≤ M j k b :=
  tsum_nonneg (weight_nn j k hb)

theorem M_S (j : ℕ) (h : Pos) : M j 0 (h.val^2) = (hcp h).S (2*j) := by
  apply tsum_congr
  intro s
  simp [weight, hcp_term]

theorem M_pos {j : ℕ} (hj : 3 ≤ j) {b : ℝ} (hb : 0 < b) : 0 < M j 0 b := by
  simpa only [← M_S, height_sq] using
    (hcp (height ⟨b,hb⟩)).S_pos (p := 2*j) (by omega)

theorem weight_deriv {j : ℕ} (hj : 0 < j) (k : ℕ) {b : ℝ} (hb : 0 < b) (s : Site) :
    HasDerivAt (fun x => weight j k x s) (-((j:ℝ)+k) * weight j (k+1) b s) b := by
  by_cases e : s = origin
  · subst s; simp [weight_origin hj, hasDerivAt_const]
  have hq := q_pos hb e
  have h : HasDerivAt (fun x => q x s) (vert s) b := by
    simpa [q] using ((hasDerivAt_id' b).mul_const (vert s)).const_add (horiz s)
  have d := (hasDerivAt_const b (vert s ^ k)).div (h.pow (j+k))
    (pow_ne_zero _ hq.ne')
  unfold weight
  convert d using 1
  have hk : j+k = j+k-1+1 := by omega
  simp only [zero_mul, zero_sub, Nat.cast_add, pow_succ, ← Nat.add_assoc]
  rw [show q b s ^ (j+k-1) = q b s ^ (j+k) / q b s by
    rw [eq_div_iff hq.ne', ← pow_succ, ← hk]]
  field_simp
  ring

theorem M_deriv {j : ℕ} (hj : 3 ≤ j) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (M j k) (-((j:ℝ)+k) * M j (k+1) b) b := by
  let c := -((j:ℝ)+k)
  have hb' : 0 < b/2 := by positivity
  have hmem : b ∈ Ioi (b/2) := by exact half_lt_self hb
  have H := hasDerivAt_tsum_of_isPreconnected
    (g := fun s x => weight j k x s) (g' := fun s x => c * weight j (k+1) x s)
    ((weight_sum hj (k+1) hb').mul_left ‖c‖) isOpen_Ioi isPreconnected_Ioi
    (fun s _ hx => weight_deriv (by omega) k (hb'.trans hx) s)
    (fun s x hx => by
      rw [norm_mul, Real.norm_of_nonneg (weight_nn _ _ (hb'.trans hx) _)]
      exact mul_le_mul_of_nonneg_left (weight_anti (by omega) _ hb' (le_of_lt hx) s)
        (norm_nonneg _))
    hmem (weight_sum hj k hb) hmem
  rw [tsum_mul_left] at H
  exact H

end LJ
end
