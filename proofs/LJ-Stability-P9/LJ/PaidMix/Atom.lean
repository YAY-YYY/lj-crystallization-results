import LJ.PaidMix.Forms
import LJ.Mix.Bands

namespace LJ.Mix
open LJ.Tri LJ.IP LJ.Stability

namespace Atom

variable {A : Atom} {i l d : ℕ} {u : Option ℕ} {x y : ℝ}

theorem paid_eval (h : A.OK) {W : Axis} {U : Edge.Budget} (hv : PaidMix.Sound A.T W U) (hw : W.Ready)
    (hr : 0 < y) (hx : Region l d u x) (hd : 0 < d) (he : x = (y/W.scale)^2)
    (hc : A.located i l d u = true) : ev (A.poly i) x = A.T.val W y := by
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
    simp [poly,hiz,Term.val,Data.fee_zero hn,ev]
  · have ha : A.T.A.grid.Active (A.T.q W * y) :=
      ⟨lower 0 (Nat.zero_le _), above_sound hz hd hx hh hS⟩
    have hi : A.T.A.grid.seek (A.T.q W * y) = i := by
      rw [Mesh.seek,dif_pos ha.exists,Nat.find_eq_iff]
      exact ⟨above_sound hu hd hx hh hS,
        fun j hj => not_lt_of_ge (lower (j+1) (Nat.succ_le_of_lt hj))⟩
    rw [poly,if_neg hlt.ne]
    exact active_eval h ha hi hh

end Atom
end LJ.Mix
