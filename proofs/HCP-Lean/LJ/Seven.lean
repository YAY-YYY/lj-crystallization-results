import LJ.BondProof
import LJ.CoverBox

/-! Combining the two correlated diagonal bonds with the five independent bonds. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

def seven (v : R6) := V (v.x/G)+V (v.y/G)+V (v.j/G)+V (v.m/G)+V (v.n/G)+
  V (Z v/G)+V (W v/G)

def debt (v : R6) (sq : Bool) :=
  (v.x/G-943/1000)^2+(v.y/G-943/1000)^2+(v.j/G-943/1000)^2+(v.m/G-943/1000)^2+(v.n/G-943/1000)^2+
    ((if sq then W v else Z v)/G-943/1000)^2

def penalty (p : Plan) (v : R6) :=
  if p.mode = 0 then 0 else 4*debt v (decide (1 < p.mode))

def limited (v : R6) (p : Plan) :=
  bond p.mu v.x+bond p.mu v.y+bond p.mu v.j+bond p.mu v.m+bond p.mu v.n+
    bond p.mz (Z v)+bond p.mw (W v)

theorem limited_eq (v : R6) (p : Plan) :
    limited v p = (H:ℝ)*(seven v-penalty p v) := by
  unfold limited bond J seven penalty debt Plan.mu Plan.mz Plan.mw
  rcases lt_trichotomy p.mode 1 with h|h|h
  · have hp : p.mode = 0 := by omega
    norm_num [hp]; ring
  · norm_num [h]; ring
  · have hp : p.mode ≠ 0 := by omega
    simp only [hp,if_false,h.ne',not_le.mpr h,decide_eq_true h,if_true,Nat.cast_zero,Nat.cast_ofNat]
    ring

variable {B : Box} {v : R6} {h u w : ℝ}

theorem diagonal_le (i : Inside B v) (a : Valid v h u w) (b : Positive B) (p : Plan) :
    (diagonal B p).atV v ≤ bond p.mz (Z v)+bond p.mw (W v) := by
  obtain ⟨iz,iw⟩ := i.diag a
  have z := lower_le iz (lt_of_lt_of_le b.y (le_max_left _ _))
    p.mz (anchor p.a 0) (-(p.tz*16*(G:ℤ)^2))
  have w := lower_le iw (lt_of_lt_of_le (by decide : 0 < 760384) (le_max_left _ _))
    p.mw (anchor p.a 1) (-(p.tw*16*(G:ℤ)^2))
  unfold diagonal Lin.atV
  dsimp only
  simp only [Z,W,Int.cast_add,Int.cast_sub,Int.cast_neg] at z w ⊢
  linarith only [z,w]

theorem finish_le (i : Inside B v) (a : Valid v h u w) (b : Positive B) (p : Plan)
    (j : ℕ) (z : Lin) :
    (finish B p j z:ℝ) ≤ z.atV v - (diagonal B p).atV v + (H:ℝ)*(seven v-penalty p v) := by
  rw [← limited_eq]
  have e := diagonal_le i a b p
  simp only [finish,Int.cast_add,limited]
  unfold Lin.atV at e ⊢
  linarith only [lower_le i.x b.x p.mu (anchor p.a (j+2)) z.c.x,
    lower_le i.y b.y p.mu (anchor p.a (j+3)) z.c.y,
    lower_le i.j b.j p.mu (anchor p.a (j+4)) z.c.j,
    lower_le i.m b.m p.mu (anchor p.a (j+5)) z.c.m,
    lower_le i.n b.n p.mu (anchor p.a (j+6)) z.c.n,
    (i.d.prod z.c.d).1,e]

end LJ.Screen
end
