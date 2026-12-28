import LJ.Mix.Bands
import LJ.Mix.Combine

/-! A single radial inequality on one common interval of the scaled grids.
Both the panel indices and all signs are checked using integers. -/
namespace LJ.Mix
open LJ.Tri LJ.IP LJ.Stability

def terms (as' : List Atom) := as'.map Atom.T

def RowsOK (as' : List Atom) := ∀ A ∈ as', A.OK

def loc (l d : ℕ) (u : Option ℕ) : List Atom → List ℕ → Bool
  | [], [] => true
  | A::as', i::is => A.located i l d u && loc l d u as' is
  | _, _ => false

def addRows : List Atom → List ℕ → Poly
  | A::as', i::is => plus (A.poly i) (addRows as' is)
  | _, _ => []

def mult (q : Poly) : Poly → Poly
  | [] => []
  | a::p => plus (times a q) (0::mult q p)

@[simp] theorem mult_ev (q p : Poly) (x : ℝ) : ev (mult q p) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mult,ev]
  | cons a p ih => rw [mult,ev_plus,ev_times,ev,ih,ev]; push_cast; ring

def remainder (W : Axis) (as' : List Atom) (is : List ℕ) : Poly :=
  plus W.rem (triple (triple (times (-1) (mult W.den (addRows as' is)))))

def panel (W : Axis) (as' : List Atom) (e : Pack.Cfg) (l d : ℕ) (u : Option ℕ)
    (is cuts : List ℕ) :=
  loc l d u as' is && decide (0 < d) && Uni.cover e (remainder W as' is) d u l cuts

def Span (W : Axis) (ts : List Term) (l d : ℕ) (u : Option ℕ) : Prop :=
  ∀ r, 0 < r → Region l d u ((r / W.scale)^2) →
    K W.p 0 (r/W.scale) + fee W ts r ≤ W.L * V r

variable {as' : List Atom} {ts : List Term} {W : Axis} {l d : ℕ} {u : Option ℕ}

theorem rows_ev (hw : W.Ready) (hs : Valid W (terms as')) (ha : RowsOK as')
    {is : List ℕ} (hc : loc l d u as' is = true) (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) (hx : Region l d u ((r/W.scale)^2)) :
    ev (addRows as' is) ((r/W.scale)^2) = fee W (terms as') r := by
  induction as' generalizing is with
  | nil =>
    cases is with
    | nil => simp [addRows,ev,terms,fee]
    | cons a t => simp [loc] at hc
  | cons A as' ih =>
    cases is with
    | nil => simp [loc] at hc
    | cons i is =>
      simp only [loc,Bool.and_eq_true] at hc
      change Valid W (A.T::terms as') at hs
      have ht : Valid W (terms as') := fun t h => hs t (List.mem_cons_of_mem _ h)
      have hh : RowsOK as' := fun B h => ha B (List.mem_cons_of_mem _ h)
      rw [addRows,ev_plus,Atom.eval (ha A List.mem_cons_self) (hs A.T List.mem_cons_self)
        hw hr hx hd rfl hc.1, ih ht hh hc.2]
      rfl

theorem panel_sound (hw : W.Ready) (hq : W.sigma = 1) (hs : Valid W (terms as'))
    (ha : RowsOK as') (e : Pack.Cfg) (is cuts : List ℕ)
    (hc : panel W as' e l d u is cuts = true) : Span W (terms as') l d u := by
  intro r hr hx
  simp only [panel,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h := Uni.cover_sound hc.1.2 hc.2 _ hx.1 (fun b hb => (hx.2 b hb).le)
  rw [remainder,ev_plus,ev_triple,ev_triple,ev_times,mult_ev,
    rows_ev hw hs ha hc.1.1 hc.1.2 hr hx,hw.identity hr,hq,div_one] at h
  have hp : 0 < ((r/W.scale)^2)^6 := pow_pos (pow_pos (div_pos hr hw.scale_pos) _) _
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos hp (hw.positive (r/W.scale)))
  refine h.trans_eq ?_
  push_cast
  ring

end LJ.Mix
