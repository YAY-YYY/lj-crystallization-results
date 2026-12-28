import LJ.Edge.RealLine

/-! Exact quadratic upper bounds for all offers on one common interval. -/
namespace LJ.Edge
open LJ.Mix LJ.Tri LJ.IP

namespace Line

def den (L : Line) : ℤ := L.n*999995*580644*10^12
def mult (L : Line) (T : Term) : ℤ := T.H*10^30 / L.den

def test (L : Line) (o : Offer) (T : Term) (l d : ℕ) (u : Option ℕ) :=
  L.matchesRamp o T l d u && decide (0 < L.n) &&
  decide (L.mult T * L.den = T.H*10^30)

def poly (L : Line) (o : Offer) (T : Term) : Poly :=
  let a := Rate.C o L.left L.right
  let b := Rate.B o L.left L.right
  let k := L.mult T
  [k*L.c*10^12*a,k*T.S*10^6*(L.c*b+L.m*a),k*T.S^2*L.m*b]

variable {L : Line} {o : Offer} {T : Term} {l d : ℕ} {u : Option ℕ} {X y : ℝ}

theorem formula (hn : 0 < L.n) (hm : L.mult T * L.den = T.H*10^30)
    (hy : y^2 = (T.S:ℝ)*X/1000000) (o : Offer) :
    T.H * (10^30 * (((L.c:ℝ) + L.m*y^2) / L.n) *
      (((Rate.C o L.left L.right:ℝ)+Rate.B o L.left L.right*y^2)/(580644*999995))) =
      ev (L.poly o T) X := by
  have hh := congrArg (Int.cast (R:=ℝ)) hm
  unfold den at hh
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at hh
  rw [hy,← mul_assoc,← mul_assoc,← hh]
  simp only [poly,ev,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Int.cast_add]
  have hp : (0:ℝ) < L.n := Nat.cast_pos.mpr hn
  field_simp
  ring

theorem majorant (hr : o.ramp.ready = true) (hd : 0 < d) (hs : 0 < T.S) (hH : 0 < T.H)
    (hx : Region l d u X) (hy : y^2 = (T.S:ℝ)*X/1000000)
    (hc : L.test o T l d u = true) :
    (T.H:ℝ) * (Offer.budget discount o).charge y ≤ ev (L.poly o T) X := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [← formula hc.1.2 hc.2 hy o,← ramp_val hr hd hs hx hy hc.1.1]
  apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg.mpr hH.le)
  exact mul_le_mul_of_nonneg_left (Rate.cost_le o y _ _)
    (mul_nonneg (by norm_num) (o.ramp.val_nonneg _))

end Line

def payOK (os : List Offer) (T : Term) (l d : ℕ) (u : Option ℕ) (hints : List Line) : Bool :=
  match os,hints with
  | [],[] => true
  | o::os,L::ls => L.test o T l d u && payOK os T l d u ls
  | _,_ => false

def payPoly (os : List Offer) (T : Term) (hints : List Line) : Poly :=
  match os,hints with
  | o::os,L::ls => plus (L.poly o T) (payPoly os T ls)
  | _,_ => []

def Prepared (os : List Offer) := ∀ o ∈ os, o.ramp.ready = true

theorem pay_le {os : List Offer} {T : Term} {l d : ℕ} {u : Option ℕ}
    {X y : ℝ} {ls : List Line} (hr : Prepared os) (hd : 0 < d)
    (hs : 0 < T.S) (hH : 0 < T.H)
    (hx : Region l d u X) (hy : y^2 = (T.S:ℝ)*X/1000000) (hc : payOK os T l d u ls = true) :
    (T.H:ℝ) * (book discount os).charge y ≤ ev (payPoly os T ls) X := by
  induction os generalizing ls with
  | nil =>
    cases ls <;> simp [book,Budget.combine,Budget.blank,payPoly,ev]
  | cons o os ih =>
    cases ls with
    | nil => simp [payOK] at hc
    | cons L ls =>
      simp only [payOK,Bool.and_eq_true] at hc
      change (T.H:ℝ) * ((Offer.budget discount o).charge y + (book discount os).charge y) ≤ _
      rw [payPoly,ev_plus,mul_add]
      exact add_le_add (Line.majorant (hr o List.mem_cons_self) hd hs hH hx hy hc.1)
        (ih (fun v hv => hr _ (List.mem_cons_of_mem _ hv)) hc.2)

end LJ.Edge
