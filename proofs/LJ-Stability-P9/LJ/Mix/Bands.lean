import LJ.Mix.Forms

/-! Check each cubic once. In an active interval the squared dilation
removes the square root. The last index denotes the inactive ray. -/
namespace LJ.Mix
open LJ.Tri LJ.IP LJ.Stability

structure Atom where
  T : Term
  row : ℕ → Poly

def Region (l d : ℕ) (u : Option ℕ) (x : ℝ) :=
  (l:ℝ)/d ≤ x ∧ ∀ b, u = some b → x < (b:ℝ)/d

namespace Atom
variable (A : Atom)
def delta (i : ℕ) : ℤ := (A.T.A.grid.band i).delta ^ 2
def part (i : ℕ) : ℤ := A.T.H / A.delta i

def checkRow (i : ℕ) := decide (A.part i * A.delta i = A.T.H) &&
  decide (A.row i = times (A.part i) (A.T.A.charge i A.T.S [1]))

def OK : Prop := ∀ i, i < A.T.A.grid.size → A.checkRow i = true

def below (i l d : ℕ) :=
  (List.range (i+1)).all fun j => decide ((A.T.A.grid.node j)^2 * d ≤ A.T.S * l)

def above (j d : ℕ) (u : Option ℕ) :=
  match u with
  | none => false
  | some b => decide (A.T.S * b ≤ (A.T.A.grid.node j)^2 * d)

def located (i l d : ℕ) (u : Option ℕ) :=
  A.below i l d && (decide (i = A.T.A.grid.size) ||
    (decide (i < A.T.A.grid.size) && A.above (i+1) d u && A.above A.T.A.grid.size d u))

def poly (i : ℕ) := if i = A.T.A.grid.size then [] else A.row i

variable {A} {i j l d : ℕ} {u : Option ℕ} {x y : ℝ}

theorem below_sound (hb : A.below i l d = true) (hd : 0 < d)
    (hx : Region l d u x) (hy : 0 ≤ y) (he : y^2 = A.T.S*x) (hj : j ≤ i) :
    (A.T.A.grid.node j:ℝ) ≤ y := by
  have ha := List.all_eq_true.mp hb j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hk : (A.T.A.grid.node j:ℝ)^2 * d ≤ A.T.S * (l:ℝ) := by
    exact_mod_cast of_decide_eq_true ha
  apply le_of_sq_le_sq _ hy
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg A.T.S))
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hd)]
  exact hk

theorem above_sound (hb : A.above j d u = true) (hd : 0 < d)
    (hx : Region l d u x) (he : y^2 = A.T.S*x) (hs : 0 < A.T.S) :
    y < (A.T.A.grid.node j:ℝ) := by
  cases u with
  | none => simp [above] at hb
  | some b =>
    simp only [above,decide_eq_true_eq] at hb
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _)
    rw [he]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (hx.2 b rfl) (Nat.cast_pos.mpr hs)) ?_
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hd)]
    exact_mod_cast hb

theorem active_eval (h : A.OK) {a : ℝ} (ha : A.T.A.grid.Active a)
    (hi : A.T.A.grid.seek a = i) (he : radius a ^ 2 = A.T.S*x) :
    ev (A.row i) x = A.T.H * A.T.A.star.fee a := by
  subst i
  have hm := h _ ha.lt_size
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at hm
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg _) ha.limits.1 2
  have hu := pow_lt_pow_left₀ ha.limits.2 ((Nat.cast_nonneg _).trans ha.limits.1) (by decide : 2 ≠ 0)
  rw [hm.2,ev_times,A.T.A.charge_ev _ _ _ x (radius a ^ 2) hl hu he.symm,
    Data.fee_eq ha,← hm.1,Int.cast_mul,delta,Int.cast_pow]
  simp only [ev,Int.cast_one,mul_zero,add_zero,mul_one,Mesh.param]
  ring

theorem eval (h : A.OK) {W : Axis} (hv : A.T.Valid W) (hw : W.Ready)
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
