import LJ.Smaller.Term
import LJ.Double.Test

namespace LJ.Mix.Atom
open LJ.Tri LJ.Stability LJ.IP
variable {A : Atom} {i l d : ℕ} {u : Option ℕ} {x y : ℝ}

theorem scaled_eval (h : A.QOK) {W : Axis} {U : Edge.Budget} (hv : Smaller.Sound A.T W U) (hw : W.Ready)
    (hr : 0 < y) (hx : Region l d u x) (hd : 0 < d) (he : x = (y/W.scale)^2)
    (hc : A.located i l d u = true) : ev (A.poly i) x = Q.armFee A.T W y := by
  have hS : 0 < A.T.S := hv.pos hw
  have hq := hv.q_pos hw
  have hp := radius_nonneg (mul_pos hq hr).le
  have hh := A.T.radius_sq hw y
  rw [← he] at hh
  simp only [located,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  have lower := fun j (hj : j ≤ i) => below_sound hc.1 hd hx hp hh hj
  rcases hc.2 with hiz | ⟨⟨hlt,hu⟩,hz⟩
  · have hn : ¬A.T.A.grid.Active (A.T.q W * y) := by
      intro ha
      exact not_lt_of_ge (lower _ hiz.ge) ha.2
    simp [poly,hiz,Q.armFee,Data.qFee_zero hn,ev]
  · have ha : A.T.A.grid.Active (A.T.q W * y) :=
      ⟨lower 0 (Nat.zero_le _), above_sound hz hd hx hh hS⟩
    have hi : A.T.A.grid.seek (A.T.q W * y) = i := by
      rw [Mesh.seek,dif_pos ha.exists,Nat.find_eq_iff]
      exact ⟨above_sound hu hd hx hh hS,
        fun j hj => not_lt_of_ge (lower (j+1) (Nat.succ_le_of_lt hj))⟩
    rw [poly,if_neg hlt.ne]
    exact qActive_eval h ha hi hh

end LJ.Mix.Atom

namespace LJ.Smaller
open LJ.Tri LJ.IP LJ.Stability LJ.Mix Finset
open LJ.Q (Approved due fees amount mass armFee boundValue topCost)
open LJ.Double (Across Global)

open LJ.PaidMix (Hints)
open LJ.Q (QRows)
open LJ.Double (panel residual rows bill bill_le locate budget)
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
        have hS : 0 < A.T.S := hT.pos hw
        rw [rows,ev_plus,ev_plus,Atom.scaled_eval (ha A List.mem_cons_self) hT
          hw hr hx hd rfl hc.1.1]
        exact add_le_add (add_le_add le_rfl
          (bill_le ho hd hS hT.hH hx (Edge.physical_sq _ hw r) hc.1.2)) (ih ht hh hc.2)

theorem panel_sound (hw : W.Ready) (hq : W.sigma = 1) (ho : Edge.Prepared os)
    (hs : Eligible W (budget os) (terms as')) (ha : QRows as') (e : Pack.Cfg)
    (is : List ℕ) (ls : Hints) (cuts : List ℕ)
    (hc : panel W os as' e l d u is ls cuts = true) : Span W os (terms as') l d u := by
  intro r hr hx
  simp only [Double.panel,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h := Uni.cover_sound hc.1.2 hc.2 _ hx.1 (fun b hb => (hx.2 b hb).le)
  rw [Double.residual,ev_plus,ev_triple,ev_triple,ev_times,mult_ev,
    hw.identity hr,hq,div_one] at h
  have hp : 0 < ((r/W.scale)^2)^6 := pow_pos (pow_pos (div_pos hr hw.scale_pos) _) _
  have ha' := rows_le hw ho hs ha hc.1.1 hc.1.2 hr hx
  refine le_trans (add_le_add le_rfl ha') ?_
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos hp (hw.positive (r/W.scale)))
  refine h.trans_eq ?_
  push_cast
  ring


def Majorizes (W : Axis) (U : Edge.Budget) (ts : List Term) := ∀ r, 0.763 ≤ r →
  K W.p 0 (r/W.scale) + fees W U ts r ≤ W.L * V r

end LJ.Smaller
