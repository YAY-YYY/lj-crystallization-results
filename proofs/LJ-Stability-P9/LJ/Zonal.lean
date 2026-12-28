import LJ.Spin

/-! A positive sum of squares for each Legendre level, including odd levels. -/
noncomputable section
namespace LJ.Spin
open Finset Complex Angular
open scoped RealInnerProductSpace ComplexConjugate

def leg (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), ((t+1)/2)^k * ((t-1)/2)^(n-k) * (n.choose k : ℝ)^2

@[simp] theorem leg_zero (t : ℝ) : leg 0 t = 1 := by simp [leg]

@[simp] theorem leg_one (n : ℕ) : leg n 1 = 1 := by
  rw [leg,sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
  · norm_num
  · intro k hk hkn
    have h : n-k ≠ 0 := by have := mem_range.mp hk; omega
    simp [zero_pow h]

def coord (x : Dir) (n k : ℕ) : ℂ :=
  amp n k (-conj (lift x).b) (lift x).a (conj (lift x).a) (lift x).b

theorem addition (x y : Dir) (n : ℕ) :
    (∑ k ∈ range (2*n+1), coord x n k * conj (coord y n k) * ((2*n).choose k : ℂ)) =
      (leg n ⟪x.val,y.val⟫:ℂ) * ((2*n).choose n : ℂ) := by
  simp only [coord,cf_map,map_neg,starRingEnd_self_apply]
  rw [binomial_pair,plus,minus]
  simp only [leg,ofReal_sum,ofReal_mul,ofReal_pow,ofReal_div,ofReal_add,ofReal_sub,
    ofReal_one,ofReal_ofNat,ofReal_natCast]

theorem zonal {ι : Type} (S : Finset ι) (u : ι → Dir) (w : ι → ℝ) (n : ℕ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * leg n ⟪(u i).val,(u j).val⟫ := by
  have h (k : ℕ) :
      0 ≤ ∑ i ∈ S, ∑ j ∈ S, ((w i * w j : ℝ) : ℂ).re *
        (coord (u i) n k * conj (coord (u j) n k) * ((2*n).choose k : ℂ)).re := by
    let f i := (w i:ℂ) * coord (u i) n k
    have hf (i j) :
        ((w i * w j : ℝ) : ℂ).re *
        (coord (u i) n k * conj (coord (u j) n k) * ((2*n).choose k : ℂ)).re =
        (f i * conj (f j) * ((2*n).choose k : ℂ)).re := by
      rw [ofReal_re,← re_ofReal_mul]
      congr 1
      simp only [f,map_mul,conj_ofReal,ofReal_mul]; ring
    simp only [hf,← re_sum,← sum_mul,← mul_sum,← map_sum,mul_conj]

    simp only [mul_re,ofReal_re,natCast_re,ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (normSq_nonneg _) (by positivity)
  have hh := sum_nonneg (s := range (2*n+1)) fun k _ => h k
  rw [sum_comm] at hh
  conv_rhs at hh =>
    arg 2; ext i; rw [sum_comm]
  simp only [← mul_sum,← re_sum,addition] at hh
  simp only [ofReal_re,mul_re,ofReal_im,natCast_re,zero_mul,
    sub_zero,← mul_assoc,← sum_mul] at hh

  exact nonneg_of_mul_nonneg_left hh (show (0:ℝ) < (2*n).choose n by exact Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

end LJ.Spin
end
