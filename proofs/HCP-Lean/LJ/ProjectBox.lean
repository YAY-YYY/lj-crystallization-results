import LJ.AreaBox

/-! The squared height is the minimum of a planar quadratic form. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

def disc (x y d s t : ℝ) := y*s^2+x*t^2-d*s*t

theorem loss_cast (x y d s t : ℤ) :
    (loss x y d s t:ℝ) = disc x y d s t := by unfold loss disc; push_cast; rfl

theorem disc_nonneg {x y d : ℝ} (hx : 0 < x) (hd : 0 ≤ 4*x*y-d^2) (s t : ℝ) :
    0 ≤ disc x y d s t := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ) < 4) hx)
  unfold disc
  linarith only [sq_nonneg (2*x*t-d*s),mul_nonneg hd (sq_nonneg s)]

def e1 (v : R6) (u w : ℝ) := v.x+v.j-v.m-2*v.x*u-v.d*w
def e2 (v : R6) (u w : ℝ) := v.y+v.j-v.n-2*v.y*w-v.d*u

theorem project (v : R6) (u w : ℝ) :
    area4 v*(trialH v u w-v.j) =
      disc v.x v.y v.d (e1 v u w) (e2 v u w) -
      disc v.x v.y v.d (v.x+v.j-v.m) (v.y+v.j-v.n) := by
  unfold area4 trialH disc e1 e2
  ring

variable {B : Box} {v : R6} {h u w : ℝ}

theorem Valid.stationary (a : Valid v h u w) :
    area4 v*(h-v.j) = -disc v.x v.y v.d (v.x+v.j-v.m) (v.y+v.j-v.n) := by
  rw [a.eh,project]
  have e : e1 v u w = 0 := by unfold e1; linarith [a.ex]
  have f : e2 v u w = 0 := by unfold e2; linarith [a.ey]
  rw [e,f]
  simp [disc]

theorem Valid.error (a : Valid v h u w) (p : Plan) :
    area4 v*((trial p.u p.v).atV v-(G:ℝ)^2*h) =
      disc v.x v.y v.d ((errX p.u p.v).atV v) ((errY p.u p.v).atV v) := by
  have e := congrArg (fun x => (G:ℝ)^2*x) a.stationary
  dsimp only at e
  unfold trial errX errY Lin.atV
  dsimp only
  push_cast
  unfold disc area4 at e ⊢
  linarith only [e]

theorem Inside.heightUpper (i : Inside B v) (a : Valid v h u w) (p : Plan) :
    h ≤ B.hr p := by
  have e := a.error p
  have t := disc_nonneg a.signs.1 a.area_pos.le ((errX p.u p.v).atV v) ((errY p.u p.v).atV v)
  rw [← e] at t
  have t1 := (sub_nonneg.mp (nonneg_of_mul_nonneg_right t a.area_pos)).trans (i.top _)
  have g : 0 < ((G:ℤ)^2:ℤ) := by norm_num [G]
  have g2 : 0 < (G:ℝ)^2 := pow_pos gp _
  have z := ceil_div ((trial p.u p.v).top B) ((G:ℤ)^2) (by exact_mod_cast g)
  simp only [Int.cast_pow,Int.cast_natCast] at z
  simp only [Box.hr,Nat.cast_min,le_min_iff]
  exact ⟨a.high,a.hj.trans i.j.2,a.hm.trans i.m.2,a.hn.trans i.n.2,
    le_toNat (((le_div_iff₀ g2).mpr (by rwa [mul_comm])).trans z)⟩

def badCorner (B : Box) : R6 := ⟨B.r.x,B.r.y,B.l.j,B.l.m,B.l.n,B.l.d⟩

theorem Inside.corner_le (i : Inside B v) (a : Valid v h u w) :
    trialH (badCorner B) u w ≤ h := by
  rw [a.eh]
  have sp := a.simplex
  have up := a.up
  have wp := a.wp
  unfold trialH badCorner
  dsimp only
  have u1 : u-1 ≤ 0 := by linarith
  have w1 : w-1 ≤ 0 := by linarith
  linarith only [mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right i.x.2 up) u1,
    mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right i.y.2 wp) w1,
    mul_le_mul_of_nonneg_right i.j.1 (show 0 ≤ 1-u-w by linarith),
    mul_le_mul_of_nonneg_right i.m.1 up,mul_le_mul_of_nonneg_right i.n.1 wp,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right i.d.1 up) wp]

theorem Inside.heightLower (i : Inside B v) (a : Valid v h u w) :
    (B.hl:ℝ) ≤ h := by
  have e := project (badCorner B) u w
  have d := a.area_pos.trans_le i.area.2
  have de : (d4 B.r B.l:ℝ) = area4 (badCorner B) := by
    simp [d4,area4,badCorner]
  have x : 0 < (badCorner B).x := a.signs.1.trans_le i.x.2
  have z := disc_nonneg x (d.le.trans de.le) (e1 (badCorner B) u w) (e2 (badCorner B) u w)
  rw [Box.hl,Nat.cast_max,Nat.cast_ofNat]
  refine max_le a.low (toNat_le ?_ (by linarith [a.low]))
  unfold corner
  dsimp only
  rw [Int.cast_add,Int.cast_natCast]
  refine le_trans (add_le_add le_rfl (div_le _ _ d)) (le_trans ?_ (i.corner_le a))
  rw [Int.cast_neg,loss_cast,de]
  push_cast
  rw [← le_sub_iff_add_le',div_le_iff₀ (d.trans_eq de)]
  change _ ≤ (trialH (badCorner B) u w-(badCorner B).j)*area4 (badCorner B)
  rw [mul_comm,e]
  simp only [badCorner] at z ⊢
  linarith only [z]

end LJ.Screen
end
