import LJ.Tail
import LJ.Exact

/-! Exact metric encoding for a finite cubical cutoff. No floating point operations. -/
noncomputable section
namespace LJ.Exact
open Finset

theorem total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

def ix (N x : ℕ) : ℤ := (x:ℤ) - N
def code (N : ℕ) (e : Bool) (x y z : ℕ) : Site := (e, ix N x, ix N y, ix N z)

theorem side_sum {A : Type} [AddCommMonoid A] (n : ℕ) (f : ℤ → A) :
    (∑ x ∈ range (2*n+1), f (ix n x)) = ∑ i ∈ side n, f i := by
  apply sum_bij' (fun x _ => ix n x) (fun i _ => (i+n).toNat)
  · intro x hx
    simp only [side, mem_Icc, ix]
    rw [mem_range] at hx; omega
  · intro i hi
    simp only [side, mem_Icc] at hi
    rw [mem_range]; omega
  · intro x _; unfold ix; omega
  · intro i hi
    simp only [side, mem_Icc] at hi
    unfold ix; omega
  · intros; rfl

theorem square_real (a b : ℕ) : (square a b : ℝ) = ((a:ℝ)-b)^2 := by
  unfold square
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub h]
    push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub h]
    push_cast; ring

theorem u_real (N : ℕ) (e : Bool) (x y z : ℕ) :
    (u N e.toNat x y : ℝ) = 36 * horiz (code N e x y z) := by
  rw [u, Nat.cast_add, Nat.cast_mul, square_real, square_real]
  cases e <;> simp [code, ix, horiz, rowX, rowY, flag] <;> ring

theorem v_real (N : ℕ) (e : Bool) (x y z : ℕ) :
    (v N e.toNat z : ℝ) = vert (code N e x y z) := by
  rw [v, square_real]
  cases e <;> simp [code, ix, vert, layer, flag] <;> ring

def piece (N D P j k : ℕ) (e : Bool) (x y z : ℕ) :=
  val D P j k (u N e.toNat x y) (v N e.toNat z)

theorem floor_bound (a b : ℕ) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  by_cases h : b = 0
  · subst b; simp
  have hb : (0:ℝ) < b := by positivity
  rw [le_div_iff₀ hb, div_le_iff₀ hb, mul_comm _ (b:ℝ)]
  constructor
  · exact_mod_cast Nat.mul_div_le a b
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a (Nat.pos_of_ne_zero h)).le

theorem grid_pos : 0 < (grid : ℝ) := by norm_num [grid]

theorem metric_identity (N D P j k : ℕ) (hD : 0 < D) (e : Bool) (x y z : ℕ) :
    let U := u N e.toNat x y
    let V := v N e.toNat z
    (↑(grid * (36*D)^(j+k) * V^k) : ℝ) / ↑((D*U + 36*P*V)^(j+k)) =
      grid * weight j k (P/(D:ℝ)) (code N e x y z) := by
  dsimp only
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, u_real N e x y z, v_real N e x y z]
  have hq : (D:ℝ) * (36 * horiz (code N e x y z)) + 36*P*vert (code N e x y z) =
      (36*D:ℝ) * q (P/(D:ℝ)) (code N e x y z) := by
    unfold q
    field_simp
    ring
  rw [hq, mul_pow (36*(D:ℝ)) (q _ _), weight]
  have hd : ((36:ℝ) * D)^(j+k) ≠ 0 := by positivity
  rw [mul_comm (grid:ℝ), mul_assoc, mul_div_mul_left _ _ hd, mul_div_assoc]

theorem piece_bound (N D P j k : ℕ) (hD : 0 < D) (e : Bool) (x y z : ℕ) :
    let w := grid * weight j k (P/(D:ℝ)) (code N e x y z)
    let t : ℝ := piece N D P j k e x y z
    t ≤ w ∧ w ≤ t+1 := by
  dsimp only [piece, val]
  rw [← metric_identity N D P j k hD e x y z]
  exact floor_bound _ _

end LJ.Exact
end
