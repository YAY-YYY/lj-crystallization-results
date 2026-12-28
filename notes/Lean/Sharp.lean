import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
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
namespace RingsLJ
variable {n : ℕ} [NeZero n]
def power (f : Fin n → ℝ) := ∑ i, (f i)^2
def diff (k : Fin n) (f : Fin n → ℝ) (i : Fin n) := f (i+k) - f i
def corr (k : Fin n) (f : Fin n → ℝ) := ∑ i, f i * f (i+k)
lemma rot (a : Fin n) (g : Fin n → ℝ) : ∑ i, g (i+a) = ∑ i, g i :=
  Equiv.sum_comp (Equiv.addRight a) g

lemma sqrot (a : Fin n) (f : Fin n → ℝ) : ∑ i, f (i+a)^2 = power f :=
  rot a (fun i => f i ^ 2)
lemma corrot (a b : Fin n) (f : Fin n → ℝ) :
    ∑ i, f (i+a)*f (i+a+b) = corr b f := rot a (fun i => f i * f (i+b))

lemma expansion (k : Fin n) (f : Fin n → ℝ) :
    power (diff k f) = 2*power f - 2*corr k f := by
  unfold power diff corr
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_assoc]
  have h := sqrot k f
  unfold power at h
  simp_rw [show ∀ i, f (i+k) * f i = f i * f (i+k) from fun i => mul_comm _ _]
  rw [h]
  ring

lemma cauchy (a : Fin n) (f : Fin n → ℝ) (r : ℝ) :
    0 ≤ (2+r^2)*power f + 2*corr (a+a) f - 4*r*corr a f := by
  have h : 0 ≤ ∑ i, (f i + f (i+a+a) - r*f (i+a))^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have h0 : ∀ i, (f i + f (i+a+a) - r*f (i+a))^2 =
      f i^2 + f (i+(a+a))^2 + r^2*f (i+a)^2 + 2*(f i*f (i+(a+a))) -
      2*r*(f i*f (i+a)) - 2*r*(f (i+a)*f (i+a+a)) := by
    intro i; rw [add_assoc i a a]; ring
  simp only [h0, sum_add_distrib, sum_sub_distrib, ← mul_sum, sqrot, corrot] at h
  unfold power corr at *
  linarith


omit [NeZero n] in
lemma ge_zero (f : Fin n → ℝ) : 0 ≤ power f :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma reverse_corr (f : Fin n → ℝ) (a b : Fin n) (h : a+b = 0) :
    corr a f = corr b f := by
  rw [← corrot b a]
  simp only [add_assoc, add_comm b a, h, add_zero, corr]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [NeZero n] in
lemma commute (f : Fin n → ℝ) (a b : Fin n) :
    diff a (diff b f) = diff b (diff a f) := by
  funext i; unfold diff; rw [add_right_comm i a b]; ring

lemma bound12 (f : Fin 12 → ℝ) :
    power (diff 4 f) ≤ (6+3*Real.sqrt 3)*power (diff 1 f) := by
  let g := diff 4 f
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have ca := cauchy (4 : Fin 12) (diff 1 f) (-1)
  rw [← reverse_corr _ 4 (4+4) (by decide)] at ca
  have up : power (diff 1 g) ≤ 3 * power (diff 1 f) := by
    unfold g
    rw [commute, expansion 4]
    linarith
  have hsum : power g + corr 4 g + corr (4+4) g = 0 := by
    unfold power corr
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    unfold g diff
    simp only [add_assoc, show (4:Fin 12)+(4+4)=0 by decide, add_zero]
    ring
  rw [← reverse_corr _ 4 (4+4) (by decide)] at hsum
  have cb := cauchy (2:Fin 12) g 1
  have cc := cauchy (1:Fin 12) g r
  rw [hr] at cc
  change 0 ≤ (2+(1:ℝ)^2)*power g + 2*corr 4 g - 4*1*corr 2 g at cb
  change 0 ≤ (2+(3:ℝ))*power g + 2*corr 2 g - 4*r*corr 1 g at cc
  have ha : (2-r)*power g ≤ power (diff 1 g) := by
    apply le_of_mul_le_mul_left _ hp
    rw [expansion 1 g]
    have hh : r^2*power g = 3*power g := by rw [hr]
    linarith
  have hb := mul_le_mul_of_nonneg_left (ha.trans up) (show 0 ≤ 2+r by positivity)
  change power g ≤ (6+3*r)*power (diff 1 f)
  have hh : r^2*power g = 3*power g := by rw [hr]
  linarith

lemma bound8 (f : Fin 8 → ℝ) : power (diff 4 f) ≤ 7*power (diff 1 f) := by
  let g := diff 4 f
  have up : power (diff 1 g) ≤ 4 * power (diff 1 f) := by
    unfold g
    rw [commute]
    have pos := ge_zero (fun i => diff 1 f (i+4) + diff 1 f i)
    let h := diff 1 f
    have e : power (diff 4 h) + power (fun i => h (i+4) + h i) =
        2*(∑ i, h (i+4)^2) + 2 * power h := by
      unfold power diff
      rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    rw [sqrot] at e
    change 0 ≤ power (fun i => h (i+4) + h i) at pos
    change power (diff 4 h) ≤ 4*power h
    linarith
  have cc : 0 ≤ (2+(7/5:ℝ)^2)*power g + 2*corr 2 g - 4*(7/5)*corr 1 g :=
    cauchy 1 g (7/5)
  have c2 : corr 2 g = 0 := by
    have h := corrot 2 2 g
    have a : (∑ i, g (i+2) * g (i+2+2)) = -corr 2 g := by
      unfold corr
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      unfold g diff
      simp only [add_assoc, show (2:Fin 8)+(2+4)=0 by decide, add_zero]
      ring
    linarith
  rw [expansion 1] at up
  change power g ≤ 7*power (diff 1 f)
  linarith [ge_zero g]

def lengthSq (x : Fin 3 → ℝ) := ∑ j, (x j)^2
def total (x : Fin n → Fin 3 → ℝ) (k : Fin n) :=
  ∑ i, lengthSq (x (i+k) - x i)
omit [NeZero n] in
lemma total_eq (x : Fin n → Fin 3 → ℝ) (k : Fin n) :
    total x k = ∑ j, power (diff k (fun i => x i j)) := by
  unfold total lengthSq power diff
  rw [sum_comm]; rfl

theorem threeCycle (x : Fin 12 → Fin 3 → ℝ) (s : ℝ)
    (sep : ∀ i, s^2 ≤ lengthSq (x (i+4) - x i)) :
    12 * s^2 ≤ (6+3*Real.sqrt 3) * total x 1 := by
  have h : (∑ _i : Fin 12, s^2) ≤ total x 4 := sum_le_sum (fun i _ => sep i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  refine h.trans ?_
  rw [total_eq,total_eq,mul_sum]
  exact sum_le_sum fun j _ => bound12 (fun i => x i j)

theorem twoCycle (x : Fin 8 → Fin 3 → ℝ) (s : ℝ)
    (sep : ∀ i, s^2 ≤ lengthSq (x (i+4) - x i)) :
    12 * s^2 ≤ (6+3*Real.sqrt 3) * total x 1 := by
  have h : (∑ _i : Fin 8, s^2) ≤ total x 4 := sum_le_sum (fun i _ => sep i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  have he : total x 4 ≤ 7*total x 1 := by
    rw [total_eq,total_eq,mul_sum]
    exact sum_le_sum fun j _ => bound8 (fun i => x i j)
  have hr : 1.5 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have ht : 0 ≤ total x 1 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hr ht]
#print axioms threeCycle
#print axioms twoCycle
end RingsLJ

namespace RingExample
abbrev K := ℤ × ℤ
abbrev Pt := K × K × K
def E (p : K) : ℝ := p.1 + p.2 * Real.sqrt 3
def sq (p : K) : K := (p.1*p.1+3*p.2*p.2, 2*p.1*p.2)
def S (p : Pt) : K := sq p.1 + sq p.2.1 + sq p.2.2
def R (p : Pt) : Fin 3 → ℝ := ![E p.1 / 6000000, E p.2.1 / 6000000, E p.2.2 / 6000000]
def len (x : Fin 3 → ℝ) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
def positive (p : K) : Prop :=
  (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (0 < p.1 ∨ 0 < p.2)) ∨
  (0 < p.1 ∧ 3*p.2*p.2 < p.1*p.1) ∨
  (0 < p.2 ∧ p.1*p.1 < 3*p.2*p.2)
instance (p : K) : Decidable (positive p) := by unfold positive; infer_instance
lemma positive_real (p : K) (h : positive p) : 0 < E p := by
  unfold E
  have hr : 0 < Real.sqrt 3 := by positivity
  have hh : ((p.2:ℝ)*Real.sqrt 3)^2 = 3*p.2*p.2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rcases h with ⟨a,b,c|c⟩|⟨a,b⟩|⟨a,b⟩
  · positivity
  · positivity
  · have u : (0:ℝ)<p.1 := by exact_mod_cast a
    have v : (3:ℝ)*p.2*p.2 < p.1*p.1 := by exact_mod_cast b
    nlinarith [sq_nonneg ((p.1:ℝ)+p.2*Real.sqrt 3)]
  · have u : (0:ℝ)<p.2 := by exact_mod_cast a
    have v : (p.1:ℝ)*p.1 < 3*p.2*p.2 := by exact_mod_cast b
    nlinarith [mul_pos u hr]

lemma esq (p : K) : E (sq p) = (E p)^2 := by
  simp [sq,E]
  linear_combination -(p.2:ℝ)^2 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
lemma eadd (p q : K) : E (p+q) = E p + E q := by simp [E];ring
lemma esub (p q : K) : E (p-q) = E p - E q := by simp [E];ring
lemma Rsub (p q : Pt) : R (p-q) = R p - R q := by
  funext j;fin_cases j <;> simp [R,esub,sub_div]
lemma Radd (p q : Pt) : R (p+q) = R p + R q := by
  funext j;fin_cases j <;> simp [R,eadd,add_div]
lemma metric (p : Pt) : len (R p) = E (S p) / 36000000000000 := by
  simp [S,eadd,esq,len,R];ring
def Z (a b c : ℤ) : Pt := ((6*a,0),(6*b,0),(6*c,0))
def X : Fin 4 → Pt := ![Z 0 0 0, Z 952426 294010 553899, Z 730824 1266176 214, Z (-188183) 951409 (-591981)]
def C : Fin 12 → K := ![(0,1534000),(2301000,0),(0,767000),(0,0),(0,-767000),(-2301000,0),
  (0,-1534000),(-2301000,0),(0,-767000),(0,0),(0,767000),(2301000,0)]
def U (i : Fin 12) : Pt := Z (-72343) 41521 985157 + (C i, C (i+9), (0,0))
def root (i : Fin 12) : Fin 4 := ⟨i.val%4, Nat.mod_lt _ (by decide)⟩
def Y (i : Fin 12) := X (root i) + U i
def level (d : ℤ) : K := (36*d*d,0)
def low (d : ℤ) (p : Pt) := positive (S p - level d)
def high (d : ℤ) (p : Pt) := positive (level d - S p)
instance (d : ℤ) (p : Pt) : Decidable (low d p) := by unfold low; infer_instance
instance (d : ℤ) (p : Pt) : Decidable (high d p) := by unfold high; infer_instance
lemma lo {p : Pt} {d : ℤ} (h : low d p) : ((d:ℝ)/1000000)^2 < len (R p) := by
  have t := positive_real _ h
  rw [esub] at t
  have l : E (level d) = 36*(d:ℝ)^2 := by simp [E,level];ring
  rw [metric];linarith
lemma hi {p : Pt} {d : ℤ} (h : high d p) : len (R p) < ((d:ℝ)/1000000)^2 := by
  have t := positive_real _ h
  rw [esub] at t
  have l : E (level d) = 36*(d:ℝ)^2 := by simp [E,level];ring
  rw [metric];linarith

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
private theorem sepYY : ∀ i j, i ≠ j →
    low 767000 (Y i - Y j) ∨ S (Y i - Y j) = level 767000 := by decide +kernel
private theorem sepXY : ∀ i j, low 767000 (X i - Y j) := by decide +kernel
private theorem sepXX : ∀ i j, i ≠ j → low 767000 (X i - X j) := by decide +kernel
private theorem graph : ∀ i, low 902680 (X i - X (i+1)) ∧ high 1141000 (X i - X (i+1)) ∧
    low 1141000 (X i - X (i+2)) := by decide +kernel
private theorem arms : ∀ i, low 902680 (U i) ∧ high 1117000 (U i) ∧
    S (U (i+1) - U i) = (14118936000000,-7059468000000) ∧
    low 229000 (U (i+1) - U i) ∧ high 229300 (U (i+1) - U i) ∧
    root (i+1) = root i + 1 ∧ root (i+4) = root i ∧
    ∀ j, root j = root i + 1 → j ≠ i+1 → low 250000 (U j-U i) := by decide +kernel

def x (i : Fin 4) := R (X i)
def u (i : Fin 12) := R (U i)
def y (i : Fin 12) := x (root i) + u i
theorem positions : (∀ i j, i ≠ j → 0.767^2 < len (x i - x j)) ∧
    (∀ i j, 0.767^2 < len (x i - y j)) ∧
    (∀ i j, i ≠ j → 0.767^2 ≤ len (y i - y j)) := by
  have hy : ∀ i, y i = R (Y i) := by intro i; unfold y x u Y; rw [Radd]
  refine ⟨fun i j h => ?_,fun i j => ?_,fun i j h => ?_⟩
  · unfold x; rw [← Rsub]; convert lo (sepXX i j h) using 1; norm_num
  · rw [hy]; unfold x; rw [← Rsub]; convert lo (sepXY i j) using 1; norm_num
  · rw [hy,hy,← Rsub]
    rcases sepYY i j h with a|a
    · apply le_of_lt; convert lo a using 1; norm_num
    · rw [metric,a]; norm_num [E,level]

theorem ringEdges (i : Fin 4) :
    0.90268^2 < len (x i - x (i+1)) ∧ len (x i - x (i+1)) < 1.141^2 ∧
    1.141^2 < len (x i - x (i+2)) := by
  obtain ⟨a,b,c⟩ := graph i
  unfold x; rw [← Rsub,← Rsub]
  refine ⟨?_,?_,?_⟩
  · convert lo a using 1; norm_num
  · convert hi b using 1; norm_num
  · convert lo c using 1; norm_num

theorem matching (i : Fin 12) :
    0.90268^2 < len (u i) ∧ len (u i) < 1.117^2 ∧
    (6 + 3*Real.sqrt 3)*len (u (i+1) - u i) = 0.767^2 ∧
    0.229^2 < len (u (i+1) - u i) ∧ len (u (i+1) - u i) < 0.2293^2 ∧
    root (i+1) = root i + 1 ∧ root (i+4) = root i ∧
    ∀ j, root j = root i + 1 → j ≠ i+1 → 0.25^2 < len (u j - u i) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := arms i
  unfold u; rw [← Rsub]
  refine ⟨?_,?_,?_,?_,?_,f,g,?_⟩
  · convert lo a using 1; norm_num
  · convert hi b using 1; norm_num
  · rw [metric,c]
    norm_num [E]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · convert lo d using 1; norm_num
  · convert hi e using 1; norm_num
  · intro j hj ne; rw [← Rsub]; convert lo (h j hj ne) using 1; norm_num

theorem monodromy : (∀ i : Fin 12, i + 4 ≠ i ∧ i + 8 ≠ i ∧ i+4+4+4=i) ∧
    ∀ j : Fin 4, (univ.filter (fun i => root i = j)).card = 3 := by decide +kernel
#print axioms positions
#print axioms ringEdges
#print axioms matching
#print axioms monodromy
end RingExample

namespace RingExample
open RingsLJ

lemma bridge (p : Fin 3 → ℝ) : lengthSq p = len p := by
  simp [lengthSq, len, Fin.sum_univ_succ, add_assoc]

theorem orbitSep (i : Fin 12) :
    0.767^2 ≤ lengthSq (u (i+4) - u i) := by
  have h := positions.2.2 (i+4) i (monodromy.1 i).1
  have z := (matching i).2.2.2.2.2.2.1
  unfold y at h
  rw [z, add_sub_add_left_eq_sub] at h
  rw [bridge]; exact h

theorem attained : (6+3*Real.sqrt 3)*total u 1 = 12 * 0.767^2 := by
  rw [total, mul_sum]
  calc
    _ = ∑ _i : Fin 12, (0.767:ℝ)^2 := by
      apply sum_congr rfl; intro i _
      rw [bridge];exact (matching i).2.2.1
    _ = _ := by simp

/-- Total squared error of twelve slots. A transposition has four additional
    (nonnegative) fixed-slot errors; only the moving orbit is needed here. -/
def admissible (cost : ℝ) : Prop :=
    (∃ v : Fin 12 → Fin 3 → ℝ, (∀ i, 0.767^2 ≤ lengthSq (v (i+4) - v i)) ∧
       total v 1 ≤ cost) ∨
    (∃ v : Fin 8 → Fin 3 → ℝ, (∀ i, 0.767^2 ≤ lengthSq (v (i+4) - v i)) ∧
       total v 1 ≤ cost)

theorem sharp :
    IsLeast {cost | admissible cost} (12 * 0.767^2/(6+3*Real.sqrt 3)) := by
  have hp : 0 < 6+3*Real.sqrt 3 := by positivity
  constructor
  · exact Or.inl ⟨u,orbitSep,(le_div_iff₀ hp).2 (by rw [mul_comm,attained])⟩
  · intro cost hc
    rw [div_le_iff₀ hp, mul_comm cost]
    rcases hc with ⟨v,hv,he⟩|⟨v,hv,he⟩
    · exact (threeCycle v 0.767 hv).trans (mul_le_mul_of_nonneg_left he hp.le)
    · exact (twoCycle v 0.767 hv).trans (mul_le_mul_of_nonneg_left he hp.le)
#print axioms sharp
#print axioms attained
end RingExample

namespace RingExample
open Function RingsLJ
abbrev Slot := Fin 12
def valid (P : Slot → Slot) (v : Slot → Fin 3 → ℝ) : Prop :=
  Injective P ∧ (∀ i, root (P i) = root i + 1) ∧ (∃ i, P^[4] i ≠ i) ∧
    ∀ i j, root i = root j → i ≠ j → 0.767^2 ≤ lengthSq (v i - v j)
def fee (P : Slot → Slot) (v : Slot → Fin 3 → ℝ) : ℝ :=
  ∑ i, lengthSq (v (P i) - v i)

theorem orbit_reduction {P : Slot → Slot} {v : Slot → Fin 3 → ℝ}
    (h : valid P v) : admissible (fee P v) := by
  obtain ⟨inj,step,⟨x,moved⟩,sep⟩ := h
  have advance (k : ℕ) : root (P^[k] x) = root x + (k : Fin 4) := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',step,ih,Nat.cast_succ,add_assoc]
  have pos := minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts x)
  have top : minimalPeriod P x ≤ 12 := by
    simpa using (minimalPeriod_le_card (f:=P) (x:=x))
  have per : P^[minimalPeriod P x] x = x := isPeriodicPt_minimalPeriod P x
  have zero : ((minimalPeriod P x : ℕ) : Fin 4) = 0 := by
    have a := advance (minimalPeriod P x)
    rw [per] at a
    exact add_left_cancel ((a.symm).trans (add_zero _).symm)
  have rem : minimalPeriod P x % 4 = 0 := by
    simpa only [Fin.val_natCast, Fin.val_zero] using congrArg Fin.val zero
  have ne4 : minimalPeriod P x ≠ 4 := by intro e; rw [e] at per; contradiction
  have cases : minimalPeriod P x = 8 ∨ minimalPeriod P x = 12 := by omega
  have witness (n : ℕ) [NeZero n] (eq : minimalPeriod P x = n) (big : 4 < n) :
      ∃ u : Fin n → Fin 3 → ℝ, (∀ i, 0.767^2 ≤ lengthSq (u (i+4) - u i)) ∧
       total u 1 ≤ fee P v := by
    let φ : Fin n → Slot := fun i => P^[i.val] x
    have one : 1 < n := by omega
    have unique : Injective φ := by
      intro i j e
      apply Fin.ext
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
        (f:=P) (x:=x) (show i.val < minimalPeriod P x by rw [eq]; exact i.isLt)
        (show j.val < minimalPeriod P x by rw [eq]; exact j.isLt)).mp e
    have move (i : Fin n) (k : ℕ) (hk : k < n) : φ (i+(k:Fin n)) = P^[i.val+k] x := by
      unfold φ
      rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt hk]
      exact (show IsPeriodicPt P n x from eq ▸ per).iterate_mod_apply _
    refine ⟨fun i => v (φ i), fun i => sep _ _ ?_ ?_, ?_⟩
    · have z := move i 4 big
      rw [show ((4:ℕ):Fin n) = 4 by norm_num] at z
      rw [z,advance, Nat.cast_add, show ((4:ℕ):Fin 4) = 0 by decide,add_zero]
      exact (advance i.val).symm
    · intro e
      have e4 : (4:Fin n) = 0 := add_left_cancel ((unique e).trans (add_zero _).symm)
      have t := congrArg Fin.val e4
      have hh : ((4:ℕ) : Fin n).val = 4 := by rw [Fin.val_natCast,Nat.mod_eq_of_lt big]
      norm_num at hh
      rw [hh, Fin.val_zero] at t
      contradiction
    · let f (j : Slot) := lengthSq (v (P j) - v j)
      calc
        _ = ∑ i : Fin n, f (φ i) := by
          apply sum_congr rfl
          intro i _
          have z := move i 1 one
          rw [Nat.cast_one,iterate_succ_apply'] at z
          change lengthSq (v (φ (i+1)) - v (φ i)) = _
          rw [z]
        _ = ∑ j ∈ univ.image φ, f j := (sum_image unique.injOn).symm
        _ ≤ ∑ j, f j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
          intro j _ _
          exact sum_nonneg (fun i _ => sq_nonneg _))
  rcases cases with e|e
  · exact Or.inr (witness 8 e (by decide))
  · exact Or.inl (witness 12 e (by decide))

theorem full_sharp :
    IsLeast {c | ∃ P v, valid P v ∧ fee P v = c} (12 * 0.767^2/(6+3*Real.sqrt 3)) := by
  constructor
  · refine ⟨fun i => i+1, u, ⟨fun i j h => add_right_cancel h,
      fun i => (matching i).2.2.2.2.2.1, ⟨0, by decide⟩, ?_⟩, ?_⟩
    · intro i j r ne
      have a := positions.2.2 i j ne
      unfold y at a
      rw [r,add_sub_add_left_eq_sub] at a
      rw [bridge];exact a
    · change total u 1 = _
      exact (eq_div_iff (by positivity : (6+3*Real.sqrt 3:ℝ) ≠ 0)).2 (by rw [mul_comm,attained])
  · rintro c ⟨P,v,h,rfl⟩
    exact sharp.2 (orbit_reduction h)
#print axioms orbit_reduction
#print axioms full_sharp
end RingExample

