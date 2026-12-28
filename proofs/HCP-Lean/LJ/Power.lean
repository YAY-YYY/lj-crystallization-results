import LJ.MetricCode
import LJ.FineCode
import LJ.ShortNumbers

/-! Integer interval multiplication and exponentiation by squaring, with directed rounding at every operation. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


namespace Code

def relates (hi : Bool) (n : ℕ) (x : ℝ) : Prop :=
  if hi then Z*x ≤ (n:ℝ) else (n:ℝ) ≤ Z*x

theorem Z_pos : (0:ℝ) < Z := by norm_num [Z]
theorem G_pos : (0:ℝ) < G := by norm_num [G]
theorem C_pos : (0:ℝ) < C := by norm_num [C,D]
theorem D_pos : (0:ℝ) < D := by norm_num [D]

theorem product_ok {hi : Bool} {u v : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : relates hi u x) (b : relates hi v y) :
    relates hi (product hi u v) (x*y) := by
  have p := Z_pos
  obtain ⟨l,r⟩ := Exact.floor_bound (u*v) Z
  rw [Nat.cast_mul] at l r
  cases hi <;> simp only [relates,product,Bool.false_eq_true,if_true,if_false,
    Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Nat.cast_add,Nat.cast_one] at a b ⊢
  · exact l.trans ((div_le_iff₀ p).mpr (by
      linarith only [mul_le_mul a b (by positivity) (by positivity)]))
  exact le_trans ((le_div_iff₀ p).mpr (by
    linarith only [mul_le_mul a b (by positivity) (by positivity)])) r

theorem power_ok {hi : Bool} {a : ℕ} {x : ℝ} (h : x ∈ Icc (0:ℝ) 1)
    (p : relates hi (a+hi.toNat) x) (f n : ℕ) :
    relates hi (power hi a f n) (x^n) := by
  induction f generalizing n with
  | zero =>
    change relates hi (if n=0 then Z else if hi then Z else 0) _
    by_cases hn : n = 0
    · cases hi <;> simp [hn,relates]
    cases hi
    · simp [relates,hn,mul_nonneg Z_pos.le (pow_nonneg h.1 n)]
    simpa [relates,hn] using mul_le_mul_of_nonneg_left (pow_le_one₀ h.1 h.2 (n := n)) Z_pos.le
  | succ f ih =>
    let t := power hi a f (n/2)
    change relates hi (if n=0 then Z else if n%2=0 then product hi t t
      else product hi (a+hi.toNat) (product hi t t)) _
    by_cases hn : n=0
    · cases hi <;> simp [hn,relates]
    rw [if_neg hn]
    have q := pow_nonneg h.1 (n/2)
    have d : relates hi (product hi t t) (x^(n/2)*x^(n/2)) :=
      product_ok q q (ih _) (ih _)
    split
    next h' =>
      rw [← pow_add,show n/2+n/2=n by omega] at d
      exact d
    next h' =>
      have e := product_ok h.1 (mul_nonneg q q) p d
      rw [← pow_add,← pow_succ',show n/2+n/2+1=n by omega] at e
      exact e

end Code

end LJ.Ewald
end
