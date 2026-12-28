import LJ.Bits

namespace LJ.Pack
open Finset

theorem sign {n b : ℕ} (a : ℕ → ℤ) (ha : ∀ i < n, |a i| < (2:ℤ)^b) (c : ℤ)
    (he : c = ∑ i ∈ range n, a i * (radix b : ℤ)^i)
    (h0 : 0 ≤ c) (ht : c.toNat &&& marks b n = 0) :
    ∀ i < n, 0 ≤ a i := by
  let R : ℤ := radix b
  let H : ℤ := (2:ℤ)^b
  have hR : R = 2*H := by unfold R H; rw [radix_eq]; push_cast; ring
  have hH : 0 < H := by unfold H; positivity
  have hRp : 0 < R := by omega
  let f := fun j => ∑ i ∈ range j, a i * R^i
  have fs (j : ℕ) : f (j+1) = f j + a j * R^j := sum_range_succ _ _
  have pw (j : ℕ) : R^(j+1) = 2*(H*R^j) := by rw [pow_succ', hR]; ring
  have hf (j : ℕ) (hj : j ≤ n) : |f j| < R^j := by
    induction j with
    | zero => simp [f]
    | succ j ih =>
      have h := Int.add_one_le_of_lt (ha j hj)
      have hm := mul_le_mul_of_nonneg_right h (pow_nonneg hRp.le j)
      change (|a j| + 1)*R^j ≤ H*R^j at hm
      rw [add_mul,one_mul] at hm
      rw [fs, pw]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      rw [abs_mul,abs_of_pos (pow_pos hRp _)]
      have hp := mul_pos hH (pow_pos hRp j)
      specialize ih (by omega)
      omega
  intro i hi
  apply le_of_not_gt
  intro hn
  have hi' := abs_lt.mp (hf i hi.le)
  have hpi := pow_pos hRp i
  have hu := mul_le_mul_of_nonneg_right (show a i ≤ -1 by omega) hpi.le
  have hl := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt (abs_lt.mp (ha i hi)).1) hpi.le
  change (-H+1)*R^i ≤ _ at hl
  rw [add_mul,neg_mul, one_mul] at hl
  rw [neg_one_mul] at hu
  have hn1 : f (i+1) < 0 := by rw [fs]; omega
  have hn2 : -(H*R^i) < f (i+1) := by rw [fs]; omega
  have hn3 : H*R^i ≤ (f (i+1)) % R^(i+1) := by
    rw [← Int.add_emod_self, Int.emod_eq_of_lt (by rw [pw]; omega) (by omega),pw]
    omega
  have hm (j : ℕ) (hj : i+1 ≤ j) : f j % R^(i+1) = f (i+1) % R^(i+1) := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      refine Eq.trans ?_ ih
      rw [fs,Int.emod_eq_emod_iff_emod_sub_eq_zero,add_sub_cancel_left]
      exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow R hj) _)
  have hh : (↑(c.toNat % radix b ^ (i+1)) : ℤ) < H*R^i := by
    unfold H R
    exact_mod_cast upper_digit ht hi
  rw [Int.natCast_emod,Int.toNat_of_nonneg h0,Nat.cast_pow] at hh
  change c % R^(i+1) < H*R^i at hh
  change c = f n at he
  rw [he,hm n hi] at hh
  exact not_le_of_gt hh hn3

end LJ.Pack

