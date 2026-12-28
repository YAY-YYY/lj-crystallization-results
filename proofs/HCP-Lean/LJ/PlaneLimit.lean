import LJ.ShellPair

/-! From the finite shells to a lower bound on the infinite near and central planes. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

open Filter Finset

theorem square_mono : Monotone square := by
  intro m n h
  change square m ⊆ square n
  intro r hr
  simp only [square,mem_product,side,Finset.mem_Icc] at hr ⊢
  omega

theorem shell_dir {n : ℕ} {r : Row} (e : r ∈ square (n+1) \ square n) :
    ∃ k : Bool, axis k r.1 r.2 = (n:ℝ)+1 ∨ axis k r.1 r.2 = -((n:ℝ)+1) := by
  simp only [mem_sdiff,square,mem_product,side,Finset.mem_Icc] at e
  have f : r.1 = (n:ℤ)+1 ∨ r.1 = -((n:ℤ)+1) ∨ r.2 = (n:ℤ)+1 ∨ r.2 = -((n:ℤ)+1) := by
    omega
  rcases f with h|h|h|h
  · exact ⟨true,.inl (by simp [axis,h])⟩
  · exact ⟨true,.inr (by simp [axis,h])⟩
  · exact ⟨false,.inl (by simp [axis,h])⟩
  · exact ⟨false,.inr (by simp [axis,h])⟩

theorem size_shell (n : ℕ) : (square (n+1) \ square n).card = 8*(n+1) := by
  apply Nat.add_right_cancel (m:=(square n).card)
  rw [card_sdiff_add_card_eq_card (square_mono (Nat.le_succ n))]
  simp only [Nat.succ_eq_add_one,square,card_product,side_card]
  ring

variable (P : Plane) (A : Cap)

theorem shell_lower (n : ℕ) (hn : 0 < n) :
    (∑ r ∈ square n, node P A A.g r) - price n/(coef P)^3 ≤
      ∑ r ∈ square (n+1), node P A A.g r := by
  have b : (∑ _r ∈ square (n+1) \ square n, (-2/coef P^3)*unit n) ≤
      ∑ r ∈ square (n+1) \ square n, (node P A A.g r + node P A A.g (-r)) := by
    refine sum_le_sum fun r hr => ?_
    obtain ⟨k,h⟩ := shell_dir hr
    exact paired P A r k (by positivity) h
  rw [sum_const,nsmul_eq_mul,size_shell,sum_add_distrib] at b
  push_cast at b
  have e := sum_sdiff (f:=node P A A.g) (square_mono (Nat.le_succ n))
  have f := sum_sdiff (f:=fun r => node P A A.g (-r)) (square_mono (Nat.le_succ n))
  rw [reflect,reflect] at f
  unfold price
  simp only [div_eq_mul_inv] at b ⊢
  linarith only [b,e,f]

theorem finite_lower (N : ℕ) :
    (∑ r ∈ square 6, node P A A.g r) -
      (∑ n ∈ range N, price (6+n))/(coef P)^3 ≤
      ∑ r ∈ square (6+N), node P A A.g r := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_div,← Nat.add_assoc]
    linarith only [ih,shell_lower P A (6+n) (by omega)]

theorem plane_lower (f : P.Fits A) :
    seven (clipped P A)+sumV rows (clipped P A)-rem (clipped P A) ≤
      P.center + P.near A := by
  obtain ⟨hs,e⟩ := node_sum P A f
  have ht : Tendsto (fun n : ℕ => square (6+n)) atTop atTop := by
    apply tendsto_atTop_finset_of_monotone (fun a b h => square_mono (Nat.add_le_add_left h 6))
    intro r
    refine ⟨r.1.natAbs+r.2.natAbs,?_⟩
    simp only [square,mem_product,side,Finset.mem_Icc]
    omega
  rw [← e]
  apply ge_of_tendsto (hs.hasSum.comp ht)
  apply Eventually.of_forall
  intro n
  refine le_trans ?_ (finite_lower P A n)
  rw [clipped,← square_sum,rem,lam_eq]
  apply sub_le_sub
  · exact sum_le_sum (fun r _ => node_clip P A r)
  · rw [← div_div]
    have p := coef_pos P
    simpa only [coef,div_div,mul_comm] using
      (div_le_div_of_nonneg_right (price_sum n) (pow_pos p 3).le)

end LJ.Screen
end
