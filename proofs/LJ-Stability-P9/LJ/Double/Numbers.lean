import LJ.Double.Global

noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

open LJ.Edge.Slope

def sepTest (b h n : ℕ) : Bool :=
  decide (2 ≤ n) &&
  decide ((h:ℤ)*(1307674368000*((unit:ℤ)*n)^15)
    < (b:ℤ)*1000*num 314159265358979 ((unit:ℤ)*n))

theorem turn_test {o : Offer} {n h : ℕ} (ht : sepTest o.b h n = true) :
    Spacing o.β ((h:ℝ)/100000) n := by
  simp only [sepTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hn : (0:ℕ) < n := by omega
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hu : (0:ℝ) < unit := by norm_num [unit]
  apply spacing_of_taylor ht.1 (by unfold Offer.β; positivity) (by positivity)
  have he := (Int.cast_lt (R:=ℝ)).mpr ht.2
  rw [Int.cast_mul ((o.b:ℤ)*1000),num_eq _ _ (by unfold unit; positivity)] at he
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_pow] at he
  have hr : (314159265358979:ℝ)/(unit*n) = piLow/n := by
    norm_num [unit,piLow]
    ring
  rw [hr,← mul_assoc ((o.b:ℝ)*1000)] at he
  have hp : 0 < 1307674368000*((unit:ℝ)*n)^15 := by positivity
  have h' := lt_of_mul_lt_mul_right he hp.le
  unfold Offer.β
  linarith only [h']

theorem small_test {o : Offer} {n : ℕ} (ht : sepTest o.b 16200 n = true) :
    Spacing o.β 0.162 n := by
  convert turn_test ht using 1
  norm_num

theorem large_test {o : Offer} {n : ℕ} (ht : sepTest o.b 38100 n = true) :
    Spacing o.β 0.381 n := by
  convert turn_test ht using 1
  norm_num

theorem next {o : Offer} {os : List Offer} {a b c f : ℕ}
    (h : Across (plusRepair (o.budget relief) a b))
    (k : Across (plusRepair (book relief os) c f)) :
    Across (plusRepair (book relief (o::os)) (a+c) (b+f)) :=
  Across.combine h k

end LJ.Double
end
