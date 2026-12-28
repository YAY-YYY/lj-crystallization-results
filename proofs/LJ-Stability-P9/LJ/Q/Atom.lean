import LJ.Q.Charge
import LJ.Q.Forms
import LJ.Mix.Bands

namespace LJ.Mix
open LJ.Tri LJ.Stability LJ.IP

namespace Atom
variable (A : Atom)
def qDelta (i : ℕ) : ℤ := (A.T.A.grid.band i).delta ^ 4
def qPart (i : ℕ) : ℤ := A.T.H / A.qDelta i

def qCheckRow (i : ℕ) := decide (A.qPart i * A.qDelta i = A.T.H) &&
  decide (A.row i = times (A.qPart i) (A.T.A.qCharge i A.T.S [1]))

def QOK : Prop := ∀ i, i < A.T.A.grid.size → A.qCheckRow i = true

variable {A} {i l d : ℕ} {u : Option ℕ} {x y : ℝ}

theorem qActive_eval (h : A.QOK) {a : ℝ} (ha : A.T.A.grid.Active a)
    (hi : A.T.A.grid.seek a = i) (he : radius a ^ 2 = A.T.S*x) :
    ev (A.row i) x = A.T.H * A.T.A.qStar.fee a := by
  subst i
  have hm := h _ ha.lt_size
  simp only [qCheckRow,Bool.and_eq_true,decide_eq_true_eq] at hm
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg _) ha.limits.1 2
  have hu := pow_lt_pow_left₀ ha.limits.2 ((Nat.cast_nonneg _).trans ha.limits.1) (by decide : 2 ≠ 0)
  rw [hm.2,ev_times,A.T.A.qCharge_ev _ _ _ x (radius a ^ 2) hl hu he.symm,
    Data.qFee_eq ha,← hm.1,Int.cast_mul,qDelta,Int.cast_pow]
  simp only [ev,Int.cast_one,mul_zero,add_zero,mul_one,Mesh.param]
  ring

theorem quadratic_eval (h : A.QOK) {W : Axis} {U : Edge.Budget} (hv : Q.Sound A.T W U) (hw : W.Ready)
    (hr : 0 < y) (hx : Region l d u x) (hd : 0 < d) (he : x = (y/W.scale)^2)
    (hc : A.located i l d u = true) : ev (A.poly i) x = Q.armFee A.T W y := by
  have hS : 0 < A.T.S := lt_of_lt_of_le (pow_pos hw.pos _) hv.hS
  have hq := zero_lt_one.trans_le (hv.ge hw)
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

end Atom
end LJ.Mix
