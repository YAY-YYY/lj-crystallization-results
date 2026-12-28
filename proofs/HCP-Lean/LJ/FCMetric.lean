import LJ.Enclosure
import LJ.SquareCode

/-! The integer model for FCC with unit nearest-neighbor distance. -/
noncomputable section
namespace LJ
open Finset

theorem summable_decay {f : Site → ℝ} (hn : ∀ s, 0 ≤ f s) {N : ℕ} (hN : 0 < N)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n : ℕ, N ≤ n → ∀ s ∈ cube (n+1) \ cube n, f s ≤ K / (↑n+1:ℝ)^6) :
    Summable f := by
  apply summable_of_sum_le (c := ∑ s ∈ cube N, f s + 18*K/(N:ℝ)^3) hn
  intro I
  let g (s : Site) := if s ∈ I then f s else 0
  have hz : ∀ s ∉ I, g s = 0 := fun s hs => if_neg hs
  have h₁ (s) : 0 ≤ g s := by unfold g;split; exact hn _;exact le_rfl
  have h₂ (s) : g s ≤ f s := by unfold g;split; exact le_rfl;exact hn _
  have e := cube_tail (summable_of_ne_finset_zero hz) h₁ hN hK (fun n he s hs => (h₂ _).trans (h n he s hs))
  rw [tsum_eq_sum hz,show ∑ i ∈ I, g i = ∑ i ∈ I, f i from
    sum_congr rfl (fun s hs => if_pos hs)] at e
  exact e.trans (add_le_add_right (sum_le_sum fun i _ => h₂ i) _)

namespace FCC

def R (s : Site) : ℝ := ((s.2.1:ℝ)+flag s/2)^2 + ((s.2.2.1:ℝ)+flag s/2)^2 + (layer s)^2/2
def term (j : ℕ) (s : Site) := 1/R s^j
def A (j : ℕ) := ∑' s, term j s

theorem R_nn (s : Site) : 0 ≤ R s := by unfold R;positivity
theorem term_nn (j : ℕ) (s : Site) : 0 ≤ term j s :=
  one_div_nonneg.mpr (pow_nonneg (R_nn s) _)

theorem outside {n : ℕ} (hn : 4 ≤ n) {s : Site} (h : s ∉ cube n) :
    (3/5:ℝ)*((n:ℝ)+1)^2 ≤ R s := by
  have hm : 5 ≤ (n:ℝ)+1 := by exact_mod_cast (show 5 ≤ n+1 by omega)
  have aux (a : ℤ) (ha : n < a.natAbs) :
      3/5*((n:ℝ)+1)^2 ≤ ((a:ℝ)+flag s/2)^2 := by
    have ea : (n:ℝ)+1 ≤ |(a:ℝ)| := by
      have k : n+1 ≤ |a| := by rw [← Int.natCast_natAbs];omega
      exact_mod_cast k
    have he : 4/5*((n:ℝ)+1) ≤ |(a:ℝ)+flag s/2| := by
      rcases le_abs.mp ea with i|i
      · linarith [le_abs_self ((a:ℝ)+flag s/2),(flag_range s).1]
      linarith [neg_le_abs ((a:ℝ)+flag s/2),(flag_range s).2]
    have hd := pow_le_pow_left₀ (by positivity) he 2
    rw [sq_abs] at hd
    nlinarith
  rw [mem_cube,depth,not_le] at h
  unfold R layer
  have e : n < s.2.1.natAbs ∨ n < s.2.2.1.natAbs ∨ n < s.2.2.2.natAbs := by omega
  rcases e with e|e|e
  · exact (aux _ e).trans (by nlinarith [sq_nonneg ((s.2.2.1:ℝ)+flag s/2),sq_nonneg (2*(s.2.2.2:ℝ)+flag s)])
  · exact (aux _ e).trans (by nlinarith [sq_nonneg ((s.2.1:ℝ)+flag s/2),sq_nonneg (2*(s.2.2.2:ℝ)+flag s)])
  exact (aux _ e).trans (by nlinarith [sq_nonneg ((s.2.1:ℝ)+flag s/2),sq_nonneg ((s.2.2.1:ℝ)+flag s/2),sq_nonneg ((s.2.2.2:ℝ)+flag s/2)])

def K (j N : ℕ) : ℝ := 1/((3/5)^3*(3/5*(N:ℝ)^2)^(j-3))

theorem shell {j N : ℕ} (hj : 3 ≤ j) (hN : 4 ≤ N) (n : ℕ) (hn : N ≤ n)
    (s : Site) (hs : s ∈ cube (n+1) \ cube n) : term j s ≤ K j N / (n+1:ℝ)^6 := by
  have e := outside (hN.trans hn) (mem_sdiff.mp hs).2
  have e' : 3/5*(N:ℝ)^2 ≤ R s := le_trans (by gcongr;exact_mod_cast Nat.le_succ_of_le hn) e
  rw [term,K,div_div]
  have hp : 0 < N := by omega
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ = (3/5*((n:ℝ)+1)^2)^3 * (3/5*(N:ℝ)^2)^(j-3) := by ring
    _ ≤ R s^3*R s^(j-3) := by gcongr; exact pow_nonneg (R_nn _) _
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hj]

theorem summable {j : ℕ} (hj : 3 ≤ j) : Summable (term j) :=
  summable_decay (term_nn _) (by decide : 0 < 4) (by unfold K;positivity) (shell hj le_rfl)

end FCC
end LJ
end
