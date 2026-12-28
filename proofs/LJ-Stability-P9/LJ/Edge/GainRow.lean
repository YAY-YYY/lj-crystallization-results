import LJ.Edge.GainCheck

/-! A row assigns a real-valued potential to every strict support size.
All rows use a common denominator n for the squared chord divided by D. -/
noncomputable section
namespace LJ.Edge.Gain

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

structure Row where
  p : ℕ
  aa : List ℕ
  bb : List ℤ

namespace Row

def A (r : Row) (k : ℕ) : ℕ := r.aa[k]?.getD 0
def B (r : Row) (k : ℕ) : ℤ := r.bb[k]?.getD 0

def checkPair (r : Row) (n k j : ℕ) : Bool :=
  let a := r.A k
  let b := r.A j
  let t := r.B k + r.B j
  if k = 0 ∨ j = 0 then
    decide (t ≤ ((if k=0 then a else 0) + (if j=0 then b else 0) : ℕ))
  else
    (if k = j then decide ((2:ℤ)*n*t ≤ a*(k:ℤ)*r.p) else true) &&
    different k j a b r.p n t

def valid (r : Row) (n m : ℕ) : Bool :=
  r.p ≤ m && (List.range 5).all fun k => (List.range 5).all fun j => r.checkPair n k j

def pay (r : Row) (X : Finset E) (v : E) : ℝ :=
  let k := (active X v).card
  r.A k * deficit X v - r.B k

variable {X : Finset E} {v w : E} {r : Row} {n m : ℕ}

theorem empty_le (hs : Sep d X) (a : ℕ) (v : E) :
    (↑(if (active X v).card = 0 then a else 0 : ℕ) : ℝ) ≤ a * deficit X v := by
  split
  next hz => rw [deficit_of_zero hz,mul_one]
  next _ => rw [Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (deficit_nn hs v)

theorem same_le {k a p : ℕ} {t : ℤ} {e f : ℝ} (hn : 0 < n)
    (he : (2:ℤ)*n*t ≤ a*(k:ℤ)*p)
    (hv : k*((p:ℝ)/n)*D ≤ 2*(D*e+D*f)) :
    (t:ℝ) ≤ a*e+a*f := by
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd := D_pos
  have ht : 2*(n:ℝ)*t ≤ a*(k:ℝ)*p := by exact_mod_cast he
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hnr] at hv
  apply (mul_le_mul_iff_of_pos_left hd).mp
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < 2*(n:ℝ))).mp
  linear_combination D*ht + (a:ℝ)*hv

theorem pair_le (hs : Sep d X) (hn : 0 < n)
    (he : r.checkPair n (active X v).card (active X w).card = true)
    (hx : ‖v-w‖^2 = ((r.p:ℝ)/n)*D) :
    (r.B (active X v).card:ℝ) + r.B (active X w).card ≤
      r.A (active X v).card * deficit X v + r.A (active X w).card * deficit X w := by
  rw [← Int.cast_add]
  simp only [checkPair] at he
  split at he
  next _ =>
    rw [decide_eq_true_eq] at he
    have ht := (Int.cast_le (R:=ℝ)).mpr he
    rw [Int.cast_natCast,Nat.cast_add] at ht
    exact ht.trans (add_le_add (empty_le hs _ _) (empty_le hs _ _))
  next hz =>
    have hk := Nat.pos_of_ne_zero fun h => hz (.inl h)
    have hj := Nat.pos_of_ne_zero fun h => hz (.inr h)
    rw [Bool.and_eq_true] at he
    by_cases hsame : active X v = active X w
    · have hv := same hs hsame
      rw [hsame,hx,← mul_assoc] at hv
      rw [hsame] at he ⊢
      have ht := he.1
      rw [if_pos rfl,decide_eq_true_eq] at ht
      exact same_le hn ht hv
    · exact different_sound hn hk (deficit_nn hs _) (deficit_nn hs _) he.2
        (weighted hs hsame hk hj (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx)

theorem bound (hs : Sep d X) (hn : 0 < n) (he : r.valid n m = true)
    (hx : ‖v-w‖^2 = ((r.p:ℝ)/n)*D) : 0 ≤ r.pay X v + r.pay X w := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_range] at he
  have ht := pair_le hs hn (he.2 _ (Nat.lt_succ_of_le (active_card hs v))
    _ (Nat.lt_succ_of_le (active_card hs w))) hx
  simp only [pay]
  linarith only [ht]

theorem chord_le (he : r.valid n m = true) : r.p ≤ m := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.1

end Row

end LJ.Edge.Gain
end
