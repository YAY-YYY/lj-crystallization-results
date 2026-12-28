import LJ.Double.Pay

/-! A proof on each half-open radial band for the two repair terms.
Both thresholds are integers after multiplication by 100 * 10^6. -/
namespace LJ.Double
open LJ.Mix LJ.IP LJ.Tri

def fits (a : ℕ) (T : Term) (l d : ℕ) (u : Option ℕ) : Bool :=
  if a*580644*d ≤ 100*T.S*l then true else
    match u with
    | none => false
    | some b => decide (100*T.S*b ≤ a*580644*d)

def mlt (T : Term) : ℤ := T.H*10^30 / (15000*580644)

def hinge (a w : ℕ) (T : Term) (l d : ℕ) : Poly :=
  if a*580644*d ≤ 100*T.S*l then []
  else [mlt T*w*a*580644,-(mlt T*w*100*T.S)]

def fixOK (T : Term) (l d : ℕ) (u : Option ℕ) : Bool :=
  decide (mlt T*(15000*580644) = T.H*10^30) &&
  fits 118 T l d u && fits 109 T l d u

def fixPoly (T : Term) (l d : ℕ) : Poly :=
  plus (hinge 118 570 T l d) (hinge 109 1270 T l d)

variable {T : Term} {l d a : ℕ} {u : Option ℕ} {X y : ℝ}

theorem hinge_val (hd : 0 < d) (hx : Region l d u X)
    (hc : fits a T l d u = true) (w : ℕ) :
    ev (hinge a w T l d) X =
      (mlt T:ℝ)*w*max 0 ((a:ℝ)*580644-100*T.S*X) := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hS : (0:ℝ) ≤ 100 * T.S := by positivity
  by_cases h : a*580644*d ≤ 100*T.S*l
  · have he : (a:ℝ)*580644*d ≤ 100*T.S*l := by exact_mod_cast h
    have hl : (a:ℝ)*580644 ≤ 100*T.S*X := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.1 hS)
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hd').mpr he
    simp only [hinge,if_pos h,ev,max_eq_left (sub_nonpos.mpr hl),mul_zero]
  simp only [fits,if_neg h] at hc
  cases u with
  | none => contradiction
  | some b =>
    have he : (100:ℝ)*T.S*b ≤ a*580644*d := by exact_mod_cast of_decide_eq_true hc
    have hl : 100*T.S*X ≤ (a:ℝ)*580644 := by
      refine le_trans (mul_le_mul_of_nonneg_left (hx.2 b rfl).le hS) ?_
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hd').mpr he
    simp only [hinge,if_neg h,ev,max_eq_right (sub_nonneg.mpr hl)]
    push_cast
    ring

theorem repair_eq (hy : y^2 = (T.S:ℝ)*X/1000000) :
    repair 3800000 16500000 y =
      (570 * max 0 (118*580644-100*T.S*X) + 1270 * max 0 (109*580644-100*T.S*X)) /
        (15000*580644) := by
  have h1 : max 0 (118*580644-100*T.S*X) = (100*580644:ℝ)*near y := by
    unfold near
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100*580644),mul_zero,hy]
    congr 1
    unfold Stability.Bond.d
    ring
  have h2 : max 0 (109*580644-100*T.S*X) =
      (100*580644:ℝ)*max 0 (1.09-y^2/Stability.Bond.d^2) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100*580644),mul_zero,hy]
    congr 1
    unfold Stability.Bond.d
    ring
  rw [h1,h2,repair,extra,far,allowance,allowance]
  push_cast
  ring

theorem fix_val (hd : 0 < d) (hx : Region l d u X)
    (hy : y^2 = (T.S:ℝ)*X/1000000) (hc : fixOK T l d u = true) :
    (T.H:ℝ)*(10^30 * repair 3800000 16500000 y) = ev (fixPoly T l d) X := by
  simp only [fixOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh := congrArg (Int.cast (R:=ℝ)) hc.1.1
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hh
  rw [fixPoly,ev_plus,hinge_val hd hx hc.1.2,hinge_val hd hx hc.2,repair_eq hy,
    ← mul_assoc,← hh]
  push_cast
  ring
end LJ.Double
