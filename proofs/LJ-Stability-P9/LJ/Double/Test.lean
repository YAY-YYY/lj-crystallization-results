import LJ.Double.Forms
import LJ.Double.Hinge
import LJ.Q.Test

namespace LJ.Double
open LJ.Tri LJ.IP LJ.Stability LJ.Mix
open LJ.PaidMix (Hints)
open LJ.Q (QRows Eligible fees)

def bill (os : List Edge.Offer) (T : Term) (l d : ℕ) (L : List Edge.Line) :=
  plus (Edge.payPoly9 os T L) (fixPoly T l d)

theorem bill_le {os : List Edge.Offer} {T : Term} {l d : ℕ} {u : Option ℕ}
    {X y : ℝ} {L : List Edge.Line} (ho : Edge.Prepared os) (hd : 0 < d)
    (hs : 0 < T.S) (hH : 0 < T.H)
    (hx : Region l d u X) (hy : y^2 = (T.S:ℝ)*X/1000000)
    (hc : (Edge.payOK9 os T l d u L && fixOK T l d u) = true) :
    (T.H:ℝ)*(budget os).charge y ≤ ev (bill os T l d L) X := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
  unfold budget plusRepair bill
  dsimp only
  rw [mul_add,ev_plus,fix_val hd hx hy h2]
  exact add_le_add (Edge.pay_le9 ho hd hs hH hx hy h1) le_rfl

def locate (os : List Edge.Offer) (l d : ℕ) (u : Option ℕ) :
    List Atom → List ℕ → Hints → Bool
  | [], [], [] => true
  | A::as', i::is, L::ls =>
      A.located i l d u && (Edge.payOK9 os A.T l d u L && fixOK A.T l d u) && locate os l d u as' is ls
  | _, _, _ => false

def rows (l d : ℕ) (os : List Edge.Offer) : List Atom → List ℕ → Hints → Poly
  | A::as', i::is, L::ls =>
      plus (plus (A.poly i) (bill os A.T l d L)) (rows l d os as' is ls)
  | _, _, _ => []

def residual (l d : ℕ) (W : Axis) (os : List Edge.Offer) (as' : List Atom) (is : List ℕ)
    (ls : Hints) : Poly :=
  plus W.rem (triple (triple (times (-1) (mult W.den (rows l d os as' is ls)))))

def panel (W : Axis) (os : List Edge.Offer) (as' : List Atom) (e : Pack.Cfg)
    (l d : ℕ) (u : Option ℕ) (is : List ℕ) (ls : Hints) (cuts : List ℕ) :=
  locate os l d u as' is ls && decide (0 < d) && Uni.cover e (residual l d W os as' is ls) d u l cuts

def Span (W : Axis) (os : List Edge.Offer) (ts : List Term) (l d : ℕ) (u : Option ℕ) : Prop :=
  ∀ r, 0 < r → Region l d u ((r / W.scale)^2) →
    K W.p 0 (r/W.scale) + fees W (budget os) ts r ≤ W.L * V r

variable {as' : List Atom} {os : List Edge.Offer} {W : Axis} {l d : ℕ} {u : Option ℕ}

theorem rows_le (hw : W.Ready) (ho : Edge.Prepared os)
    (hs : Eligible W (budget os) (terms as')) (ha : QRows as')
    {is : List ℕ} {ls : Hints} (hc : locate os l d u as' is ls = true) (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) (hx : Region l d u ((r/W.scale)^2)) :
    fees W (budget os) (terms as') r ≤ ev (rows l d os as' is ls) ((r/W.scale)^2) := by
  induction as' generalizing is ls with
  | nil => cases is <;> cases ls <;> simp [rows,ev,terms,fees]
  | cons A as' ih =>
    cases is with
    | nil => simp [locate] at hc
    | cons i is =>
      cases ls with
      | nil => simp [locate] at hc
      | cons L ls =>
        rw [locate,Bool.and_eq_true,Bool.and_eq_true] at hc
        change Eligible W (budget os) (A.T::terms as') at hs
        have ht : Eligible W (budget os) (terms as') := fun t h => hs t (List.mem_cons_of_mem _ h)
        have hh : QRows as' := fun B h => ha B (List.mem_cons_of_mem _ h)
        have hT := hs A.T List.mem_cons_self
        have hS : 0 < A.T.S := lt_of_lt_of_le (pow_pos hw.pos _) hT.hS
        rw [rows,ev_plus,ev_plus,Atom.quadratic_eval (ha A List.mem_cons_self) hT
          hw hr hx hd rfl hc.1.1]
        exact add_le_add (add_le_add le_rfl
          (bill_le ho hd hS hT.hH hx (Edge.physical_sq _ hw r) hc.1.2)) (ih ht hh hc.2)

theorem panel_sound (hw : W.Ready) (hq : W.sigma = 1) (ho : Edge.Prepared os)
    (hs : Eligible W (budget os) (terms as')) (ha : QRows as') (e : Pack.Cfg)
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

end LJ.Double
