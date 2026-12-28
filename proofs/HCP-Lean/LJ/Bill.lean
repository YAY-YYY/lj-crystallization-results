import LJ.HeatProfile
import LJ.ZoneProof

/-! Separate convexity lets the kernel check just the nine vertices of a four-piece upper bound. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

open Theta

variable {P : Plane} {m : ℕ} {x y h d : ℝ}

theorem height_ge (a : 145924 ≤ x) : heightMin ≤ 2*√(x/G) := by
  have k : (382/1000:ℝ)^2 ≤ x/G := by norm_num [G]; linarith
  unfold heightMin
  linarith only [le_sqrt_of_sq_le k]

theorem temp_convex (w : Rule P (shape m) (tailC m)) :
    ConvexOn ℝ (Ici 145924) (temp m) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  rw [mem_Ici] at hx hy
  have dx := height_ge hx
  have dy := height_ge hy
  have tx : 0 < x/G := div_pos (by linarith) gp
  have ty : 0 < y/G := div_pos (by linarith) gp
  have h0 : heightMin ≤ a*(2*√(x/G))+b*(2*√(y/G)) := by
    calc
      heightMin = a*heightMin+b*heightMin := by rw [← add_mul,hab,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left dx ha) (mul_le_mul_of_nonneg_left dy hb)
  have h1 : a*(2*√(x/G))+b*(2*√(y/G)) ≤ 2*√(a*(x/G)+b*(y/G)) := by
    linarith only [rootJ tx.le ty.le ha hb hab]
  have h2 := (rule_anti w h0 h1).trans (w.convex.2 dx dy ha hb hab)
  have h3 := mul_le_mul_of_nonneg_left (sqJ tx ty ha hb hab)
    (mul_nonneg w.positive (by norm_num [cTail] : 0 ≤ cTail))
  simp only [smul_eq_mul,temp] at h2 ⊢
  rw [show (a*x+b*y)/G = a*(x/G)+b*(y/G) by ring]
  simp only [div_eq_mul_inv] at h2 h3 ⊢
  linarith only [h2,h3]

def scaled (m : ℕ) (h d : ℝ) := (S:ℝ)*G*bill m h d

theorem convex_h (w : Rule P (shape m) (tailC m)) (hd : 0 < d) :
    ConvexOn ℝ (Ici 145924) (fun h => scaled m h d) := by
  have g := gp
  have s := sp
  have z : 0 ≤ (S:ℝ)*G*π/√(d/G) := by positivity
  have e : (fun h => scaled m h d) =
      (fun h => ((S:ℝ)*G*π/√(d/G)) • temp m h) := by
    ext h
    simp only [scaled,bill,smul_eq_mul]
    ring
  rw [e]
  exact (temp_convex w).smul z

theorem convex_d (w : Rule P (shape m) (tailC m)) (hh : 0 < h) :
    ConvexOn ℝ (Ioi 0) (scaled m h) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  rw [mem_Ioi] at hx hy
  have k := sqrtJ (div_pos hx gp) (div_pos hy gp) ha hb hab
  have c := mul_le_mul_of_nonneg_left k
    (mul_nonneg (mul_nonneg (mul_nonneg sp.le gp.le) pi_pos.le) (temp_pos w hh))
  simp only [smul_eq_mul,scaled,bill]
  rw [show (a*x+b*y)/G = a*(x/G)+b*(y/G) by ring]
  simp only [div_eq_mul_inv] at c ⊢
  linarith only [c]

theorem between {A : Set ℝ} {f : ℝ → ℝ} (c : ConvexOn ℝ A f) {l x r : ℝ}
    (al : l ∈ A) (ar : r ∈ A) (lx : l ≤ x) (xr : x ≤ r) {u v : ℝ}
    (l1 : f l ≤ u+v*l) (r1 : f r ≤ u+v*r) : f x ≤ u+v*x := by
  rcases lx.eq_or_lt with e|e
  · exact e ▸ l1
  rcases xr.eq_or_lt with t|t
  · exact t.symm ▸ r1
  have q := c.secant_mono_aux1 al ar e t
  apply (mul_le_mul_iff_of_pos_left (sub_pos.mpr (e.trans t))).mp
  linarith only [q,mul_le_mul_of_nonneg_left l1 (sub_nonneg.mpr xr),
    mul_le_mul_of_nonneg_left r1 (sub_nonneg.mpr lx)]

theorem between_h (w : Rule P (shape m) (tailC m)) (hd : 0 < d) (p : Plan)
    (t k : ℕ) (lx : 145924 ≤ x) (xh : x ≤ h) (hy : h ≤ y)
    (l : scaled m x d ≤ planeVal p t k x d)
    (r : scaled m y d ≤ planeVal p t k y d) :
    scaled m h d ≤ planeVal p t k h d := by
  have e (z : ℝ) : planeVal p t k z d = planeVal p t k 0 d + (-(t:ℝ))*z := by
    unfold planeVal; ring
  rw [e] at l r ⊢
  exact between (convex_h w hd) lx (lx.trans (xh.trans hy)) xh hy l r

theorem between_d (w : Rule P (shape m) (tailC m)) (hh : 0 < h) (p : Plan)
    (t k : ℕ) (lx : 0 < x) (xd : x ≤ d) (dy : d ≤ y)
    (l : scaled m h x ≤ planeVal p t k h x)
    (r : scaled m h y ≤ planeVal p t k h y) :
    scaled m h d ≤ planeVal p t k h d := by
  have e (z : ℝ) : planeVal p t k h z = planeVal p t k h 0 + (-(k:ℝ))*z := by
    unfold planeVal; ring
  rw [e] at l r ⊢
  exact between (convex_d w hh) lx (lx.trans_le (xd.trans dy)) xd dy l r

end LJ.Screen
end
