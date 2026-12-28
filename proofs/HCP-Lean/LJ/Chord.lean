import LJ.Curve

/-! A continuous concave minorant for the residual bonds. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

theorem d_upper {x : ℝ} (h : 0 < x) : J' 0 x ≤ 123/100 := by
  rcases le_total x (6/5) with h1|h1
  · exact (dMono le_rfl h h1 (by norm_num [K])).trans (by norm_num [J'])
  rcases le_total (121/100) x with h2|h2
  · exact (dAnti le_rfl (by norm_num) h2 (by norm_num [K])).trans (by norm_num [J'])
  have hx : x^3 ≤ (121/100:ℝ)^3 := by gcongr
  have h3 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)
  have h4 := mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg h.le 6)
  have k : 0 ≤ 6*(1-x^3)+123/100*x^7 := by
    nlinarith only [h3,h4,hx]
  simp only [J',mul_zero,zero_mul,sub_zero]
  rw [div_le_iff₀ (by positivity)]
  linarith

def cutQ : ℝ := 121/100
def constant : ℝ := V cutQ - 123/100*cutQ

def under (x : ℝ) := if x ≤ cutQ then constant+123/100*x else V x

private theorem slope_bound {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    V y - V x ≤ 123/100*(y-x) := by
  rcases h.eq_or_lt with e|e
  · simp [e]
  obtain ⟨z,hz,k⟩ := mvt _ _ (fun _ => J_deriv 0) hx e
  simp only [J,zero_mul,sub_zero] at k
  exact k.le.trans (mul_le_mul_of_nonneg_right (d_upper (hx.trans hz.1)) (sub_nonneg.mpr h))

theorem under_le {x : ℝ} (hx : 0 < x) :
    under x ≤ V x ∧ under x ≤ constant+123/100*x := by
  unfold under
  split
  next h =>
    refine ⟨?_,le_rfl⟩
    unfold constant
    linarith [slope_bound hx h]
  next h =>
    refine ⟨le_rfl,?_⟩
    unfold constant
    linarith [slope_bound (show 0 < cutQ by norm_num [cutQ]) (le_of_not_ge h)]

theorem under_line {l x r b p : ℝ} (hl : 0 < l) (lx : l ≤ x) (xr : x ≤ r)
    (a : b+p*l ≤ under l) (c : b+p*r ≤ under r) : b+p*x ≤ V x := by
  have hx := hl.trans_le lx
  have hr := hx.trans_le xr
  have f := a.trans (under_le hl).2
  have g := c.trans (under_le hr).2
  have cr := c.trans (under_le hr).1
  rcases le_total x cutQ with xc|xc
  · have e := (under_le hx).1
    rw [under,if_pos xc] at e
    exact (linear_between lx xr f g).trans e
  have p0 : 0 < cutQ := by norm_num [cutQ]
  have n0 : K 0 cutQ ≤ 0 := by norm_num [cutQ,K]
  rcases le_total l cutQ with lc|lc
  · have z := linear_between lc (xc.trans xr) f g
    unfold constant at z
    simpa only [J,zero_mul,sub_zero] using
      (chord_below le_rfl p0 n0 (b:=b) (p:=p) (r:=r)
        (by simp only [J,zero_mul,sub_zero]; linarith)
        (by simpa only [J,zero_mul,sub_zero] using cr) xc xr)
  · simpa only [J,zero_mul,sub_zero] using
      (chord_below le_rfl hl ((K_anti le_rfl p0 lc).trans n0) (b:=b) (p:=p) (r:=r)
        (by simpa only [J,zero_mul,sub_zero] using a.trans (under_le hl).1)
        (by simpa only [J,zero_mul,sub_zero] using cr) lx xr)

end LJ.Screen
end
