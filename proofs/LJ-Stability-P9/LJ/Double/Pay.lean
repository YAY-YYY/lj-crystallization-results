import LJ.Double.Global
import LJ.Edge.Pay

namespace LJ.Double
open LJ.Stability.Bond LJ.Edge LJ.Edge.Rate

def saving9 (o : Offer) : ℤ := if o.b = 0 then 0 else 9

theorem relief_eq (o : Offer) : relief o = (saving9 o:ℝ)/100 := by
  unfold relief saving9
  split <;> norm_num

namespace Rate9

def C (o : Offer) (i j : Bool) : ℤ :=
  (100 - saving9 o)*580644 - 100*(flag i+flag j)*(580644 - 200*(o.b:ℤ)^2)
def B (o : Offer) (i j : Bool) : ℤ :=
  100*200*(flag i*(o.a:ℤ)^2+flag j*(100-(o.a:ℤ))^2)

theorem cost_le (o : Offer) (r : ℝ) (i j : Bool) :
    cost o.α o.β r - relief o ≤ ((C o i j:ℝ) + B o i j * r^2)/(580644*100) := by
  have h0 := endpoint_le i o.α o.β r
  have h1 := endpoint_le j (1-o.α) o.β r
  rw [relief_eq]
  unfold cost C B
  push_cast
  unfold Offer.α Offer.β d at *
  norm_num at h0 h1 ⊢
  linarith only [h0,h1]

end Rate9
end LJ.Double

namespace LJ.Edge
open LJ.Mix LJ.Tri LJ.IP LJ.Double

namespace Line

def den9 (L : Line) : ℤ := L.n*100*580644*10^12
def mult9 (L : Line) (T : Term) : ℤ := T.H*10^30 / L.den9

def test9 (L : Line) (o : Offer) (T : Term) (l d : ℕ) (u : Option ℕ) :=
  L.matchesRamp o T l d u && decide (0 < L.n) &&
  decide (L.mult9 T * L.den9 = T.H*10^30)

def poly9 (L : Line) (o : Offer) (T : Term) : Poly :=
  let a := Rate9.C o L.left L.right
  let b := Rate9.B o L.left L.right
  let k := L.mult9 T
  [k*L.c*10^12*a,k*T.S*10^6*(L.c*b+L.m*a),k*T.S^2*L.m*b]

variable {L : Line} {o : Offer} {T : Term} {l d : ℕ} {u : Option ℕ} {X y : ℝ}

theorem formula9 (hn : 0 < L.n) (hm : L.mult9 T * L.den9 = T.H*10^30)
    (hy : y^2 = (T.S:ℝ)*X/1000000) (o : Offer) :
    T.H * (10^30 * (((L.c:ℝ) + L.m*y^2) / L.n) *
      (((Rate9.C o L.left L.right:ℝ)+Rate9.B o L.left L.right*y^2)/(580644*100))) =
      ev (L.poly9 o T) X := by
  have hh := congrArg (Int.cast (R:=ℝ)) hm
  unfold den9 at hh
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at hh
  rw [hy,← mul_assoc,← mul_assoc,← hh]
  simp only [poly9,ev,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Int.cast_add]
  have hp : (0:ℝ) < L.n := Nat.cast_pos.mpr hn
  field_simp
  ring

theorem majorant9 (hr : o.ramp.ready = true) (hd : 0 < d) (hs : 0 < T.S) (hH : 0 < T.H)
    (hx : Region l d u X) (hy : y^2 = (T.S:ℝ)*X/1000000)
    (hc : L.test9 o T l d u = true) :
    (T.H:ℝ) * (Offer.budget relief o).charge y ≤ ev (L.poly9 o T) X := by
  simp only [test9,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [← formula9 hc.1.2 hc.2 hy o,← ramp_val hr hd hs hx hy hc.1.1]
  apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg.mpr hH.le)
  exact mul_le_mul_of_nonneg_left (Rate9.cost_le o y _ _)
    (mul_nonneg (by norm_num) (o.ramp.val_nonneg _))

end Line

def payOK9 (os : List Offer) (T : Term) (l d : ℕ) (u : Option ℕ) (hints : List Line) : Bool :=
  match os,hints with
  | [],[] => true
  | o::os,L::ls => L.test9 o T l d u && payOK9 os T l d u ls
  | _,_ => false

def payPoly9 (os : List Offer) (T : Term) (hints : List Line) : Poly :=
  match os,hints with
  | o::os,L::ls => plus (L.poly9 o T) (payPoly9 os T ls)
  | _,_ => []

theorem pay_le9 {os : List Offer} {T : Term} {l d : ℕ} {u : Option ℕ}
    {X y : ℝ} {ls : List Line} (hr : Prepared os) (hd : 0 < d)
    (hs : 0 < T.S) (hH : 0 < T.H)
    (hx : Region l d u X) (hy : y^2 = (T.S:ℝ)*X/1000000) (hc : payOK9 os T l d u ls = true) :
    (T.H:ℝ) * (book relief os).charge y ≤ ev (payPoly9 os T ls) X := by
  induction os generalizing ls with
  | nil =>
    cases ls <;> simp [book,Budget.combine,Budget.blank,payPoly9,ev]
  | cons o os ih =>
    cases ls with
    | nil => simp [payOK9] at hc
    | cons L ls =>
      simp only [payOK9,Bool.and_eq_true] at hc
      change (T.H:ℝ) * ((Offer.budget relief o).charge y + (book relief os).charge y) ≤ _
      rw [payPoly9,ev_plus,mul_add]
      exact add_le_add (Line.majorant9 (hr o List.mem_cons_self) hd hs hH hx hy hc.1)
        (ih (fun v hv => hr _ (List.mem_cons_of_mem _ hv)) hc.2)

end LJ.Edge
