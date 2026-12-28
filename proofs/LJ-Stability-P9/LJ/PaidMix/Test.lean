import LJ.PaidMix.Atom
import LJ.PaidMix.Combine
import LJ.Edge.Pay

/-! An interval is certified only when all four independent checks succeed:
the arm index, the ramp equations, the common denominator, and the sign
certificate for the remainder including the edge majorants. -/
namespace LJ.PaidMix
open LJ.Tri LJ.IP LJ.Stability LJ.Mix

noncomputable def funds (os : List Edge.Offer) := Edge.book Edge.discount os

abbrev Hints := List (List Edge.Line)

def locate (os : List Edge.Offer) (l d : ℕ) (u : Option ℕ) :
    List Atom → List ℕ → Hints → Bool
  | [], [], [] => true
  | A::as', i::is, L::ls =>
      A.located i l d u && Edge.payOK os A.T l d u L && locate os l d u as' is ls
  | _, _, _ => false

def rows (os : List Edge.Offer) : List Atom → List ℕ → Hints → Poly
  | A::as', i::is, L::ls =>
      plus (plus (A.poly i) (Edge.payPoly os A.T L)) (rows os as' is ls)
  | _, _, _ => []

def residual (W : Axis) (os : List Edge.Offer) (as' : List Atom) (is : List ℕ)
    (ls : Hints) : Poly :=
  plus W.rem (triple (triple (times (-1) (mult W.den (rows os as' is ls)))))

def panel (W : Axis) (os : List Edge.Offer) (as' : List Atom) (e : Pack.Cfg)
    (l d : ℕ) (u : Option ℕ) (is : List ℕ) (ls : Hints) (cuts : List ℕ) :=
  locate os l d u as' is ls && decide (0 < d) && Uni.cover e (residual W os as' is ls) d u l cuts

def Span (W : Axis) (os : List Edge.Offer) (ts : List Term) (l d : ℕ) (u : Option ℕ) : Prop :=
  ∀ r, 0 < r → Region l d u ((r / W.scale)^2) →
    K W.p 0 (r/W.scale) + fees W (funds os) ts r ≤ W.L * V r

variable {as' : List Atom} {os : List Edge.Offer} {W : Axis} {l d : ℕ} {u : Option ℕ}

theorem rows_le (hw : W.Ready) (ho : Edge.Prepared os)
    (hs : Eligible W (funds os) (terms as')) (ha : RowsOK as')
    {is : List ℕ} {ls : Hints} (hc : locate os l d u as' is ls = true) (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) (hx : Region l d u ((r/W.scale)^2)) :
    fees W (funds os) (terms as') r ≤ ev (rows os as' is ls) ((r/W.scale)^2) := by
  induction as' generalizing is ls with
  | nil => cases is <;> cases ls <;> simp [rows,ev,terms,fees]
  | cons A as' ih =>
    cases is with
    | nil => simp [locate] at hc
    | cons i is =>
      cases ls with
      | nil => simp [locate] at hc
      | cons L ls =>
        simp only [locate,Bool.and_eq_true] at hc
        change Eligible W (funds os) (A.T::terms as') at hs
        have ht : Eligible W (funds os) (terms as') := fun t h => hs t (List.mem_cons_of_mem _ h)
        have hh : RowsOK as' := fun B h => ha B (List.mem_cons_of_mem _ h)
        have hT := hs A.T List.mem_cons_self
        have hS : 0 < A.T.S := lt_of_lt_of_le (pow_pos hw.pos _) hT.hS
        rw [rows,ev_plus,ev_plus,Atom.paid_eval (ha A List.mem_cons_self) hT
          hw hr hx hd rfl hc.1.1]
        exact add_le_add (add_le_add le_rfl
          (Edge.pay_le ho hd hS hT.hH hx (Edge.physical_sq _ hw r) hc.1.2)) (ih ht hh hc.2)

theorem panel_sound (hw : W.Ready) (hq : W.sigma = 1) (ho : Edge.Prepared os)
    (hs : Eligible W (funds os) (terms as')) (ha : RowsOK as') (e : Pack.Cfg)
    (is : List ℕ) (ls : Hints) (cuts : List ℕ)
    (hc : panel W os as' e l d u is ls cuts = true) : Span W os (terms as') l d u := by
  intro r hr hx
  simp only [panel,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h := Uni.cover_sound hc.1.2 hc.2 _ hx.1 (fun b hb => (hx.2 b hb).le)
  rw [residual,ev_plus,ev_triple,ev_triple,ev_times,mult_ev,
    hw.identity hr,hq,div_one] at h
  have hp : 0 < ((r/W.scale)^2)^6 := pow_pos (pow_pos (div_pos hr hw.scale_pos) _) _
  have ha' := rows_le hw ho hs ha hc.1.1 hc.1.2 hr hx
  refine le_trans (add_le_add le_rfl ha') ?_
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos hp (hw.positive (r/W.scale)))
  refine h.trans_eq ?_
  push_cast
  ring

end LJ.PaidMix
