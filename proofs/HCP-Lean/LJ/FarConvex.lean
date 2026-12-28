import LJ.LayerBound
import Mathlib.Analysis.Convex.Deriv

/-! Convexity of both far-layer majorants as functions of actual height. -/
noncomputable section
namespace LJ.Theta
open Set Real Filter
open scoped Topology

def heightMin : ℝ := 764/1000

theorem convex_of_calc (f g h : ℝ → ℝ)
    (hf : ∀ z, 0 < z → HasDerivAt f (g z) z)
    (hg : ∀ z, 0 < z → HasDerivAt g (h z) z)
    (hn : ∀ z, heightMin ≤ z → 0 ≤ h z) : ConvexOn ℝ (Ici heightMin) f := by
  have hp (z : ℝ) (hz : z ∈ Ici heightMin) : 0 < z :=
    lt_of_lt_of_le (by norm_num [heightMin]) hz
  have h₂ (z : ℝ) (hz : 0 < z) : HasDerivAt (deriv f) (h z) z := by
    refine (hg z hz).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hz] with w hw
    exact (hf w hw).deriv
  have d : DifferentiableOn ℝ f (Ici heightMin) :=
    fun z hz => (hf z (hp z hz)).differentiableAt.differentiableWithinAt
  apply convexOn_of_deriv2_nonneg (convex_Ici _) d.continuousOn (d.mono interior_subset)
  · exact fun z hz => (h₂ z (hp _ (interior_subset hz))).differentiableAt.differentiableWithinAt
  intro z hz
  change 0 ≤ deriv (deriv f) z
  rw [(h₂ z (hp z (interior_subset hz))).deriv]
  exact hn z (interior_subset hz)

def dc (T z : ℝ) :=
  (exp (-(T*z^2))*(4+4*(T*z^2)+2*(T*z^2)^2)-4)/z^5

def ddc (T z : ℝ) :=
  (20-exp (-(T*z^2))*(20+20*(T*z^2)+10*(T*z^2)^2+4*(T*z^2)^3))/z^6

theorem cut_deriv (T : ℝ) {z : ℝ} (hz : 0 < z) : HasDerivAt (cut T) (dc T z) z := by
  have h := ((hasDerivAt_id' z).pow 2).const_mul T
  convert (((h.const_add 1).mul h.neg.exp).const_sub 1).div
    ((hasDerivAt_id' z).pow 4) (by exact pow_ne_zero 4 hz.ne') using 1
  unfold dc
  norm_num
  field_simp
  ring

theorem dc_deriv (T : ℝ) {z : ℝ} (hz : 0 < z) : HasDerivAt (dc T) (ddc T z) z := by
  have h := ((hasDerivAt_id' z).pow 2).const_mul T
  have v := ((h.const_mul 4).const_add 4).add ((h.pow 2).const_mul 2)
  convert ((h.neg.exp.mul v).sub_const 4).div ((hasDerivAt_id' z).pow 5)
    (by exact pow_ne_zero 5 hz.ne') using 1
  unfold ddc
  norm_num
  field_simp
  ring

theorem exp_low {u : ℝ} (hu : 1 ≤ u) :
    exp (-u)*(20+20*u+10*u^2+4*u^3) ≤ 20 := by
  have h := sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos u)]
  linarith [mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg (show 0 ≤ u by linarith) 3),
    pow_nonneg (show 0 ≤ u by linarith) 3]

theorem cut_convex {T : ℝ} (hT : 4 ≤ T) : ConvexOn ℝ (Ici heightMin) (cut T) := by
  apply convex_of_calc _ (dc T) (ddc T) (fun _ => cut_deriv T) (fun _ => dc_deriv T)
  intro z hz
  have hu : 1 ≤ T*z^2 :=
    le_trans (by norm_num [heightMin] : (1:ℝ) ≤ 4*heightMin^2)
      (mul_le_mul hT (pow_le_pow_left₀ (by norm_num [heightMin]) hz 2) (by positivity) (by linarith))
  exact div_nonneg (sub_nonneg.mpr (exp_low hu)) (by positivity)

theorem rough_convex : ConvexOn ℝ (Ici heightMin) rough :=
  ((cut_convex (show (4:ℝ) ≤ 22/5 by norm_num)).smul (by norm_num : (0:ℝ) ≤ 400/1000)).add
    ((cut_convex (show (4:ℝ) ≤ 5 by norm_num)).smul (by norm_num : (0:ℝ) ≤ 621/1000))

def df (d z : ℝ) := -4/z^5+240*d/z^11-20160*d^2/z^17
def ddf (d z : ℝ) := 20/z^6-2640*d/z^12+342720*d^2/z^18

theorem dPow (c : ℝ) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x : ℝ => c/x^n) (-(n:ℝ)*c/z^(n+1)) z := by
  cases n with
  | zero => simpa using hasDerivAt_const z c
  | succ n =>
    convert (hasDerivAt_const z c).div ((hasDerivAt_id' z).pow (n+1))
      (by exact pow_ne_zero _ hz.ne') using 1
    simp only [Nat.add_sub_cancel,zero_mul,zero_sub,mul_one,pow_succ]
    field_simp
    ring

theorem fine_convex (d : ℝ) : ConvexOn ℝ (Ici heightMin) (fine d) := by
  apply convex_of_calc _ (df d) (ddf d)
  · intro z hz
    convert ((dPow 1 4 hz).sub (dPow (24*d) 10 hz)).add (dPow (1260*d^2) 16 hz) using 1
    unfold df
    norm_num
    ring
  · intro z hz
    convert ((dPow (-4) 5 hz).add (dPow (240*d) 11 hz)).sub (dPow (20160*d^2) 17 hz) using 1
    unfold ddf
    norm_num
    ring
  intro z hz
  have hp : 0 < z := lt_of_lt_of_le (by norm_num [heightMin]) hz
  have he : ddf d z = (20*(z^6-66*d)^2 + 255600*d^2)/z^18 := by
    unfold ddf
    field_simp
    ring
  rw [he]
  positivity

end LJ.Theta
end
