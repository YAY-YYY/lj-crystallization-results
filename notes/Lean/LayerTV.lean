import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
noncomputable section
open Finset
set_option maxHeartbeats 1800000

namespace LayerTV
/-- Values include their constant extensions outside the layer interval. -/
def jump (u : ℤ → ℝ) (j : ℤ) := u (j+1) - u j
def left (u : ℤ → ℝ) (j : ℤ) := max (-jump u j) 0
def right (u : ℤ → ℝ) (j : ℤ) := max (jump u j) 0
def excess (u : ℤ → ℝ) (t : ℕ) (j : ℤ) :=
  u (j-t) - u j + (u (j+1+t) - u (j+1))
def bound (u : ℤ → ℝ) (t : ℕ) (j : ℤ) :=
  ∑ i ∈ range t, (left u (j-i-1) + right u (j+1+i))

lemma step (u : ℤ → ℝ) (j : ℤ) (t : ℕ) :
    excess u t j ≤ bound u t j := by
  induction t with
  | zero => simp [excess,bound]
  | succ t ih =>
    unfold bound at *
    rw [sum_range_succ]
    have a : u (j-t-1)-u (j-t) ≤ left u (j-t-1) := by
      unfold left jump; rw [sub_add_cancel, neg_sub]; exact le_max_left _ _
    have b : u (j+1+t+1)-u (j+1+t) ≤ right u (j+1+t) := le_max_left _ _
    unfold excess at *
    rw [Nat.cast_succ,← sub_sub,← add_assoc (j+1)]
    linarith

lemma shift_le (W S : Finset ℤ) (f : ℤ → ℝ) (a : ℤ)
    (pos : ∀ i, 0 ≤ f i) (supp : ∀ i, i ∉ W → f i = 0) :
    ∑ j ∈ S, f (j+a) ≤ ∑ i ∈ W, f i := by
  have inj : Set.InjOn (fun j : ℤ => j+a) (↑S : Set ℤ) :=
    fun i _ j _ h => add_right_cancel h
  let T := S.image (fun j => j+a)
  calc
    _ = ∑ i ∈ T, f i := (sum_image inj).symm
    _ ≤ ∑ i ∈ W ∪ T, f i :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun i _ _ => pos i)
    _ = _ := (sum_subset subset_union_left (fun i _ hi => supp i hi)).symm

lemma total (W S : Finset ℤ) (u : ℤ → ℝ)
    (support : ∀ j, j ∉ W → jump u j = 0) (t : ℕ) :
    ∑ j ∈ S, bound u t j ≤ (t:ℝ) * ∑ j ∈ W, |jump u j| := by
  unfold bound
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range t, ∑ j ∈ W, |jump u j| := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_add_distrib]
      have a := shift_le W S (left u) (-(i:ℤ)-1) (fun _ => le_max_right _ _)
        (fun j hj => by simp [left,support j hj])
      have b := shift_le W S (right u) (1+i) (fun _ => le_max_right _ _)
        (fun j hj => by simp [right,support j hj])
      simp only [← add_sub_assoc, ← add_assoc, ← sub_eq_add_neg] at a b
      refine (add_le_add a b).trans ?_
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j _
      unfold left right
      rcases le_total 0 (jump u j) with h|h
      · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,abs_of_nonneg h,zero_add]
      · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,abs_of_nonpos h,add_zero]
    _ = _ := by simp

lemma triangle (k : ℕ) : (∑ t ∈ range k, (t:ℝ)) = (k:ℝ)*(k-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

/-- The variation constant for every finite set of seams and every k. -/
theorem variation (W S : Finset ℤ) (u : ℤ → ℝ)
    (support : ∀ j, j ∉ W → jump u j = 0) (k : ℕ) (hk : 0 < k) :
    ∑ j ∈ S, max (((∑ t ∈ range k, excess u t j) / (2*k:ℝ))) 0 ≤
      ((k:ℝ)-1)/4 * ∑ j ∈ W, |jump u j| := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  calc
    _ ≤ ∑ j ∈ S, (∑ t ∈ range k, bound u t j)/(2*k:ℝ) := by
      apply sum_le_sum
      intro j _
      apply max_le
      · exact div_le_div_of_nonneg_right (sum_le_sum (fun t _ => step u j t)) (by positivity)
      · apply div_nonneg _ (by positivity)
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          add_nonneg (le_max_right _ _) (le_max_right _ _)
    _ = (∑ t ∈ range k, ∑ j ∈ S, bound u t j)/(2*k:ℝ) := by
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [sum_comm]
    _ ≤ (∑ t ∈ range k, (t:ℝ) * ∑ j ∈ W, |jump u j|)/(2*k:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun t _ => total W S u support t)) (by positivity)
    _ = _ := by
      rw [← sum_mul, triangle, div_eq_iff (by positivity : (2*k:ℝ) ≠ 0)]
      ring

/-- Budget after lifting and deletion. b = number of internal seams. -/
theorem layer_margin (b d : ℕ) (M E : ℝ) (hm : 0.988 * b ≤ M)
    (base : 5.23*0.988 + (5.23-3.96-0.86-0.176)*M -
       0.048*(b+1) + 0.06*d ≤ E) :
    5.11+0.18*b+0.06*d < E := by
  linarith [Nat.cast_nonneg (α := ℝ) b]
/-- A bounded end correction excludes a seam or deletion per period.
    'block' quantifies the estimated excess for each number of copies. -/
theorem no_recurrent_cost (a : ℝ) (ha : 0 < a) (Q : ℕ → ℝ)
    (C : ℝ) (ends : ∀ n : ℕ, Q n ≤ C)
    (price : ℕ → ℕ) (charge : ∀ n, a * price n ≤ Q n)
    (m : ℕ) (copies : ∀ n, n * m ≤ price n) : m = 0 := by
  by_contra hn
  obtain ⟨n,h⟩ := exists_nat_gt (C / a)
  have h1 : n ≤ price n := (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hn)).trans (copies n)
  have q := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h1) ha.le
  have t := (div_lt_iff₀ ha).mp h
  linarith [ends n, charge n]
#print axioms no_recurrent_cost
#print axioms variation
#print axioms layer_margin

def a (i : ℕ) : ℝ := 1 / ((i:ℝ)+2)^4
def b (i : ℕ) : ℝ := ((i:ℝ)+1) / ((i:ℝ)+2)^4
def A (n : ℕ) : ℝ := 1 / (3 * ((n:ℝ)+1)^3)
def B (n : ℕ) : ℝ := 1 / (2 * ((n:ℝ)+1)^2)

lemma tails (i : ℕ) : a i + A (i+1) ≤ A i ∧ b i + B (i+1) ≤ B i := by
  let x : ℝ := i+1
  have h : 0 < x := by unfold x; positivity
  have e : (i:ℝ)+2=x+1 := by unfold x;ring
  unfold a b A B
  rw [Nat.cast_succ,e]
  change 1 / (x+1)^4 + 1 / (3 * (x+1)^3) ≤ 1 / (3 * x^3) ∧
         x / (x+1)^4 + 1 / (2 * (x+1)^2) ≤ 1 / (2 * x^2)
  have t : 0 < x+1 := by positivity
  constructor
  · rw [← sub_nonneg, show 1 / (3*x^3) - (1 / (x+1)^4 + 1 / (3*(x+1)^3)) =
        (6*x^2+4*x+1)/(3*x^3*(x+1)^4) by field_simp;ring]
    positivity
  · rw [← sub_nonneg, show 1 / (2*x^2) - (x / (x+1)^4 + 1 / (2*(x+1)^2)) =
        (5*x^2+4*x+1)/(2*x^2*(x+1)^4) by field_simp;ring]
    positivity

lemma budgets (n : ℕ) :
    10.43 * (∑ i ∈ range n, a i) < 0.86 ∧
    (10.43/4) * (∑ i ∈ range n, b i) < 0.314 := by
  have h : ∀ m : ℕ, 10 ≤ m →
      10.43*((∑ i ∈ range m, a i) + A m) < 0.86 ∧
      (10.43/4)*((∑ i ∈ range m, b i) + B m) < 0.314 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num [sum_range_succ, a,b,A,B]
    | succ i _ ih =>
      rw [sum_range_succ,sum_range_succ]
      obtain ⟨u,v⟩ := tails i
      constructor <;> linarith [ih.1,ih.2]
  let m := max 10 n
  have H := h m (le_max_left _ _)
  have u : ∑ i ∈ range n, a i ≤ ∑ i ∈ range m, a i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right _ _))
      (fun _ _ _ => by unfold a; positivity)
  have v : ∑ i ∈ range n, b i ≤ ∑ i ∈ range m, b i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right _ _))
      (fun _ _ _ => by unfold b; positivity)
  have f : 0 < A m := by unfold A; positivity
  have g : 0 < B m := by unfold B; positivity
  constructor <;> linarith [H.1,H.2]

def excessSum (u : ℤ → ℝ) (S : Finset ℤ) (k : ℕ) :=
  ∑ j ∈ S, max ((∑ t ∈ range k, excess u t j) / (2*k:ℝ)) 0

theorem remote (W S : Finset ℤ) (u : ℤ → ℝ)
    (supp : ∀ j, j ∉ W → jump u j = 0)
    (M : ℝ) (hm : 0 ≤ M) (tv : (∑ i ∈ W, |jump u i|) ≤ 0.56*M) (n : ℕ) :
    (∑ i ∈ range n, 10.43*a i*(M + excessSum u S (i+2))) ≤ (0.86+0.176)*M := by
  calc
    _ ≤ ∑ i ∈ range n, (10.43*M*a i + (10.43/4)*(0.56*M)*b i) := by
      apply sum_le_sum
      intro i _
      have h := variation W S u supp (i+2) (by omega)
      have p : excessSum u S (i+2) ≤ ((i:ℝ)+1)/4 * (0.56*M) := by
        apply h.trans
        push_cast
        rw [show ((i:ℝ)+2-1)/4 = ((i:ℝ)+1)/4 by ring]
        exact mul_le_mul_of_nonneg_left tv (by positivity)
      have q := mul_le_mul_of_nonneg_left p (show 0 ≤ 10.43*a i by unfold a; positivity)
      rw [mul_add]
      exact (add_le_add_left q (10.43*a i*M) |>.trans_eq (by unfold a b;ring))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have v := budgets n
      linarith [mul_le_mul_of_nonneg_right v.1.le hm,mul_le_mul_of_nonneg_right v.2.le hm]
#print axioms budgets
#print axioms remote
end LayerTV
namespace LayerTV
def mass (u : ℤ → ℝ) (j : ℤ) : ℝ := (u j + u (j+1))/2

lemma density_range (r : ℝ) (lo : 0.869 ≤ r) (hi : r ≤ 1.003) :
    0.988 ≤ 1/r^4 ∧ 1/r^4 ≤ 1.754 := by
  have hr : 0 < r := by linarith
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.869) lo 4
  have b := pow_le_pow_left₀ hr.le hi 4
  rw [le_div_iff₀ (by positivity : 0 < r^4), div_le_iff₀ (by positivity : 0 < r^4)]
  constructor <;> linarith

theorem stack_budget (W S : Finset ℤ) (r : ℤ → ℝ)
    (lo : ∀ i, 0.869 ≤ r i) (hi : ∀ i, r i ≤ 1.003)
    (support : ∀ j, j ∉ W → r (j+1) = r j) (n d : ℕ) (E : ℝ)
    (base : let u := fun i => 1/(r i)^4
            let M := ∑ j ∈ W, mass u j
            5.23*0.988 + (5.23-3.96)*M -
             (∑ i ∈ range n, 10.43*a i*(M + excessSum u S (i+2))) -
             0.048*((W.card:ℝ)+1) + 0.06*d ≤ E) :
    5.11 + 0.18*W.card + 0.06*d < E := by
  let u := fun i => 1/(r i)^4
  let M := ∑ j ∈ W, mass u j
  have rng (i : ℤ) : 0.988 ≤ u i ∧ u i ≤ 1.754 := density_range _ (lo i) (hi i)
  have hm : 0.988 * W.card ≤ M := by
    have p : ∑ _j ∈ W, (0.988:ℝ) ≤ M := by
      apply sum_le_sum
      intro i _
      unfold mass
      linarith [(rng i).1,(rng (i+1)).1]
    simpa [mul_comm] using p
  have tv : ∑ j ∈ W, |jump u j| ≤ 0.56 * M := by
    unfold M
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold mass jump
    apply abs_le.mpr
    constructor <;> linarith [(rng i).1,(rng i).2,(rng (i+1)).1,(rng (i+1)).2]
  have supp : ∀ j, j ∉ W → jump u j = 0 := by
    intro j h
    unfold jump u
    rw [support j h,sub_self]
  have q := remote W S u supp M (le_trans (by positivity) hm) tv n
  apply layer_margin W.card d M E hm
  change 5.23*0.988 + (5.23-3.96)*M -
    (∑ i ∈ range n, 10.43*a i*(M + excessSum u S (i+2))) -
    0.048*((W.card:ℝ)+1) + 0.06*d ≤ E at base
  linarith
#print axioms density_range
#print axioms stack_budget
end LayerTV
