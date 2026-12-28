import LJ.Boxes

/-! A bound uniform in the direction of a label and valid at any aspect ratio. -/
noncomputable section
namespace LJ
open Finset

theorem flag_range (s : Site) : 0 ≤ flag s ∧ flag s ≤ 1 := by
  unfold flag
  split <;> norm_num

private lemma shift_sq {x m e : ℝ} (hm : 5 ≤ m) (hx : m ≤ |x|) (he : e ∈ Set.Icc (0:ℝ) 1) :
    (3/5)*m^2 ≤ (3/4)*(x+e/3)^2 := by
  have h : (14/15)*m ≤ |x+e/3| := by
    rcases le_abs.mp hx with hh | hh
    · linarith [le_abs_self (x+e/3), he.1]
    · linarith [neg_le_abs (x+e/3), he.2]
  have k := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ (14/15)*m) h 2
  rw [sq_abs] at k
  nlinarith [sq_nonneg m]

private lemma layer_sq {x m e : ℝ} (hm : 5 ≤ m) (hx : m ≤ |x|) (he : e ∈ Set.Icc (0:ℝ) 1) :
    3*m^2 ≤ (2*x+e)^2 := by
  have h : (9/5)*m ≤ |2*x+e| := by
    rcases le_abs.mp hx with hh | hh
    · linarith [le_abs_self (2*x+e), he.1]
    · linarith [neg_le_abs (2*x+e), he.2]
  have k := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ (9/5)*m) h 2
  rw [sq_abs] at k
  nlinarith [sq_nonneg m]

theorem q_outside {b c : ℝ} (hb : 0 < b) (hc : c ≤ 3/5) (hcb : c ≤ 3*b)
    {n : ℕ} (hn : 4 ≤ n) {s : Site} (hs : s ∉ cube n) :
    c * (↑n+1:ℝ)^2 ≤ q b s := by
  rw [mem_cube] at hs
  have hm : 5 ≤ (n:ℝ)+1 := by exact_mod_cast (by omega : 5 ≤ n+1)
  have hd : n+1 ≤ s.2.1.natAbs ∨ n+1 ≤ s.2.2.1.natAbs ∨ n+1 ≤ s.2.2.2.natAbs := by
    unfold depth at hs; omega
  have cast (x : ℤ) (h : n+1 ≤ x.natAbs) : (n:ℝ) + 1 ≤ |(x:ℝ)| := by
    have hz : (n:ℤ)+1 ≤ |x| := by rw [← Int.natCast_natAbs]; omega
    exact_mod_cast hz
  have hx : 3/4 * rowX s ^ 2 ≤ horiz s := by
    unfold horiz; nlinarith [sq_nonneg (rowX s + 2*rowY s)]
  have hy : 3/4 * rowY s ^ 2 ≤ horiz s := by
    unfold horiz; nlinarith [sq_nonneg (2*rowX s + rowY s)]
  have hi : horiz s ≤ q b s := le_add_of_nonneg_right (mul_nonneg hb.le (vert_nn s))
  have hcm := mul_le_mul_of_nonneg_right hc (sq_nonneg ((n:ℝ)+1))
  rcases hd with h|h|h
  · exact hcm.trans ((shift_sq hm (cast _ h) (flag_range s)).trans (hx.trans hi))
  · exact hcm.trans ((shift_sq hm (cast _ h) (flag_range s)).trans (hy.trans hi))
  · have hz : 3*((n:ℝ)+1)^2 ≤ vert s := layer_sq hm (cast _ h) (flag_range s)
    unfold q
    nlinarith only [horiz_nn s, mul_le_mul_of_nonneg_left hz hb.le,
      mul_le_mul_of_nonneg_right hcb (sq_nonneg ((n:ℝ)+1))]

def tail (N j k : ℕ) (b c : ℝ) :=
  18 * (1 / (c^3 * (c*(N:ℝ)^2)^(j-3) * b^k)) / (N:ℝ)^3

theorem moment_tail {j : ℕ} (hj : 3 ≤ j) (k : ℕ) {b c : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hc' : c ≤ 3/5) (hcb : c ≤ 3*b) {N : ℕ} (hN : 4 ≤ N) :
    M j k b ≤ ∑ s ∈ cube N, weight j k b s + tail N j k b c := by
  unfold tail
  apply cube_tail (weight_sum hj k hb) (weight_nn j k hb) (by omega) (by positivity)
  intro n hNn s hs
  have ha := q_outside hb hc' hcb (hN.trans hNn) (mem_sdiff.mp hs).2
  have hw := weight_bound (j := j) (by omega) k hb s
  have hle : c*(N:ℝ)^2 ≤ q b s := by
    have hn : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hNn
    refine le_trans ?_ ha
    gcongr
    linarith
  have e : c^3 * (c*(N:ℝ)^2)^(j-3) * b^k * ((n:ℝ)+1)^6 ≤ q b s ^ j * b^k := by
    calc
      _ = ((c*((n:ℝ)+1)^2)^3 * (c*(N:ℝ)^2)^(j-3))* b^k := by ring
      _ ≤ (q b s ^ 3 * q b s ^ (j-3)) * b^k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) ha _)
          (pow_le_pow_left₀ (by positivity) hle _) (by positivity) (pow_nonneg (q_nn s hb.le) _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj]
  refine hw.trans ?_
  rw [← div_mul_eq_div_div, ← div_mul_eq_div_div]
  exact one_div_le_one_div_of_le (by positivity) e

end LJ
end
