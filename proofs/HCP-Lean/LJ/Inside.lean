import LJ.TreeCode
import LJ.Reduction

/-! The checker uses grid coordinates scaled by G, including the squared height. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

abbrev R6 := Vec ℝ

def Within (l r : ℕ) (x : ℝ) : Prop := l ≤ x ∧ x ≤ r

structure Inside (B : Box) (v : R6) : Prop where
  x : Within B.l.x B.r.x v.x
  y : Within B.l.y B.r.y v.y
  j : Within B.l.j B.r.j v.j
  m : Within B.l.m B.r.m v.m
  n : Within B.l.n B.r.n v.n
  d : Within B.l.d B.r.d v.d

def Z (v : R6) := v.x+v.y-v.d
def W (v : R6) := v.m+v.n+v.d-v.j
def area4 (v : R6) := 4*v.x*v.y-v.d^2
def trialH (v : R6) (u w : ℝ) :=
  v.x*u*(u-1)+v.y*w*(w-1)+v.j*(1-u-w)+v.m*u+v.n*w+v.d*u*w

structure Valid (v : R6) (h u w : ℝ) : Prop where
  xl : 793881 ≤ v.x
  xy : v.x ≤ v.y
  dl : 0 ≤ v.d
  dx : v.d ≤ v.x
  wl : 760384 ≤ W v
  low : 145924 ≤ h
  high : h ≤ G
  hj : h ≤ v.j
  hm : h ≤ v.m
  hn : h ≤ v.n
  up : 0 ≤ u
  wp : 0 ≤ w
  simplex : u+w ≤ 1
  ex : v.x+v.j-v.m = 2*v.x*u+v.d*w
  ey : v.y+v.j-v.n = 2*v.y*w+v.d*u
  eh : h = trialH v u w

theorem gp : 0 < (G:ℝ) := by norm_num [G]
theorem hp : 0 < (H:ℝ) := by norm_num [H,S,G]
theorem sp : 0 < (S:ℝ) := by norm_num [S]

theorem div_le (a b : ℤ) (hb : 0 < (b:ℝ)) : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ hb).mpr
  exact_mod_cast Int.ediv_mul_le a (show b ≠ 0 by exact_mod_cast hb.ne')

theorem ceil_div (a b : ℤ) (hb : 0 < (b:ℝ)) : (a:ℝ)/b ≤ ((-(-a/b):ℤ):ℝ) := by
  have h := div_le (-a) b hb
  push_cast at *
  rw [neg_div] at h
  linarith

theorem toNat_le {x : ℤ} {y : ℝ} (h : (x:ℝ) ≤ y) (hy : 0 ≤ y) : (x.toNat:ℝ) ≤ y := by
  by_cases hx : 0 ≤ x
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg hx]; exact h
  · rw [Int.toNat_of_nonpos (le_of_not_ge hx),Nat.cast_zero]; exact hy

theorem le_toNat {x : ℤ} {y : ℝ} (h : y ≤ (x:ℝ)) : y ≤ x.toNat := by
  exact h.trans (by exact_mod_cast Int.self_le_toNat x)

variable {B : Box} {v : R6} {h u w : ℝ}

theorem Valid.signs (a : Valid v h u w) :
    0 < v.x ∧ 0 < v.y ∧ 0 < h ∧ 0 < v.j ∧ 0 < v.m ∧ 0 < v.n ∧
    0 < Z v ∧ 0 < W v ∧ 0 < area4 v := by
  have xx := a.xl
  have xy := a.xy
  have dx := a.dx
  have dl := a.dl
  have ar : 0 < area4 v := by
    unfold area4
    nlinarith
  have zz : 0 < Z v := by unfold Z; linarith
  exact ⟨by linarith,by linarith,by linarith [a.low],by linarith [a.low,a.hj],
    by linarith [a.low,a.hm], by linarith [a.low,a.hn],zz,by linarith [a.wl],ar⟩

def Lin.atV (z : Lin) (v : R6) : ℝ :=
  (z.a:ℝ)+(z.c.x:ℝ)*v.x+(z.c.y:ℝ)*v.y+(z.c.j:ℝ)*v.j+(z.c.m:ℝ)*v.m+(z.c.n:ℝ)*v.n+(z.c.d:ℝ)*v.d

theorem Lin.at_plus (a b : Lin) : (a.plus b).atV v = a.atV v + b.atV v := by
  simp only [atV,plus,Int.cast_add]
  ring

theorem Lin.at_times (r : ℤ) (a : Lin) : (a.times r).atV v = (r:ℝ)*a.atV v := by
  simp only [atV,times,Int.cast_mul]
  ring

theorem Lin.at_shift (a : Lin) (r : ℤ) : (a.shift r).atV v = a.atV v + r := by
  simp only [atV,shift,Int.cast_add]
  ring

theorem Within.prod {l r : ℕ} {x : ℝ} (h : Within l r x) (a : ℤ) :
    (edge l r a:ℝ) ≤ (a:ℝ)*x ∧ (a:ℝ)*x ≤ (peak l r a:ℝ) := by
  unfold edge peak
  push_cast
  rcases le_total 0 (a:ℝ) with ha|ha
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h.1 ha),
      (mul_le_mul_of_nonneg_left h.2 ha).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h.2 ha),
      (mul_le_mul_of_nonpos_left h.1 ha).trans (le_max_left _ _)⟩

theorem Inside.top (a : Inside B v) (z : Lin) : z.atV v ≤ (z.top B:ℝ) := by
  unfold Lin.atV Lin.top
  simp only [Int.cast_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) (a.x.prod z.c.x).2) (a.y.prod z.c.y).2) (a.j.prod z.c.j).2) (a.m.prod z.c.m).2) (a.n.prod z.c.n).2) (a.d.prod z.c.d).2

theorem Inside.size (a : Inside B v) (z : Lin) : |z.atV v| ≤ (z.size B:ℝ) := by
  have h := a.top z.neg
  simp only [Lin.neg,Lin.at_times,Int.cast_neg,Int.cast_one,neg_one_mul] at h
  rw [Lin.size,Int.cast_max,abs_le]
  exact ⟨neg_le.mp (h.trans (le_max_right _ _)),(a.top z).trans (le_max_left _ _)⟩

end LJ.Screen
end
