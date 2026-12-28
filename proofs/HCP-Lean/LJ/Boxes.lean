import LJ.Moments

/-! Cubical exhaustion in integer site labels. -/
noncomputable section
namespace LJ
open Finset

def side (n : ℕ) : Finset ℤ := Icc (-↑n) ↑n
def cube (n : ℕ) := (univ : Finset Bool) ×ˢ side n ×ˢ side n ×ˢ side n
def depth (s : Site) : ℕ := max s.2.1.natAbs (max s.2.2.1.natAbs s.2.2.2.natAbs)

theorem mem_cube (n : ℕ) (s : Site) : s ∈ cube n ↔ depth s ≤ n := by
  simp only [cube, side, mem_product, mem_univ, mem_Icc, depth, true_and, max_le_iff]
  omega

theorem cube_mono {n m : ℕ} (h : n ≤ m) : cube n ⊆ cube m :=
  fun _ hs => (mem_cube _ _).mpr (((mem_cube _ _).mp hs).trans h)

theorem side_card (n : ℕ) : (side n).card = 2*n+1 := by
  rw [side, Int.card_Icc]
  omega

theorem cube_card (n : ℕ) : (cube n).card = 2*(2*n+1)^3 := by
  simp only [cube, card_product, card_univ, Fintype.card_bool, side_card]
  ring

theorem shell_card (n : ℕ) : (cube (n+1) \ cube n).card = 48*(n+1)^2 + 4 := by
  have e := card_sdiff_add_card_eq_card (cube_mono (Nat.le_succ n))
  rw [cube_card, cube_card] at e
  apply Nat.add_right_cancel (m := 2*(2*n+1)^3)
  rw [e, Nat.succ_eq_add_one]
  ring

private lemma reciprocal_step {x : ℝ} (hx : 0 < x) :
    52 / (x+1)^4 ≤ 18/x^3 - 18/(x+1)^3 := by
  rw [le_sub_iff_add_le, show 52 / (x+1)^4 + 18/(x+1)^3 =
    (52 + 18*(x+1))/(x+1)^4 by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg x, pow_pos hx 3]

/-- A discrete integral comparison with an explicit error at every cutoff. -/
theorem cube_tail {f : Site → ℝ} (hs : Summable f) (hn : ∀ s, 0 ≤ f s)
    {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n : ℕ, N ≤ n → ∀ s ∈ cube (n+1) \ cube n, f s ≤ K / (↑n+1:ℝ)^6) :
    ∑' s, f s ≤ ∑ s ∈ cube N, f s + 18*K / (N:ℝ)^3 := by
  have step (n : ℕ) (hNn : N ≤ n) :
      ∑ s ∈ cube (n+1) \ cube n, f s ≤ 18*K/(n:ℝ)^3 - 18*K/(↑n+1:ℝ)^3 := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast hN.trans_le hNn
    have ht := sum_le_card_nsmul _ f _ (h n hNn)
    rw [nsmul_eq_mul, shell_card] at ht
    push_cast at ht
    calc
      _ ≤ _ := ht
      _ ≤ (52*(↑n+1:ℝ)^2)*(K/(↑n+1:ℝ)^6) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = K * (52/(↑n+1:ℝ)^4) := by field_simp; ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left (reciprocal_step hp) hK using 1
        ring
  have core (m : ℕ) (hm : N ≤ m) :
      ∑ s ∈ cube m, f s + 18*K/(m:ℝ)^3 ≤ ∑ s ∈ cube N, f s + 18*K/(N:ℝ)^3 := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ n hNn ih =>
      rw [← sum_sdiff (cube_mono (Nat.le_succ n)), Nat.cast_add, Nat.cast_one]
      linarith [step n hNn]
  apply hs.tsum_le_of_sum_le
  intro a
  let m := max N (a.sup depth)
  have hsub : a ⊆ cube m := fun s hs' =>
    (mem_cube _ _).mpr (le_trans (le_sup (f := depth) hs') (le_max_right _ _))
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hn i)).trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ 18*K/(m:ℝ)^3)).trans (core m (le_max_left _ _)))

end LJ
end
