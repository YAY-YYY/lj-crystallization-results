import LJ.Inside

/-! Single change of curvature for each penalized bond. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

def J (μ x : ℝ) := V x - μ*(x-943/1000)^2
def J' (μ x : ℝ) := 6*(x^3-1)/x^7 - 2*μ*(x-943/1000)
def K (μ x : ℝ) := 42-24*x^3-2*μ*x^8
def tangent (μ t x : ℝ) := J μ t+J' μ t*(x-t)

theorem J_deriv (μ : ℝ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (J μ) (J' μ x) x := by
  have a := hasDerivAt_id' x
  convert (((hasDerivAt_const x (1:ℝ)).div (a.pow 6) (by positivity)).sub
    ((hasDerivAt_const x (2:ℝ)).div (a.pow 3) (by positivity))).sub
    (((a.sub_const (943/1000)).pow 2).const_mul μ) using 1
  unfold J'
  norm_num
  field_simp
  ring

theorem J'_deriv (μ : ℝ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (J' μ) (K μ x / x^8) x := by
  have a := hasDerivAt_id' x
  convert ((((a.pow 3).sub_const 1).const_mul 6).div (a.pow 7) (by positivity)).sub
    ((a.sub_const (943/1000)).const_mul (2*μ)) using 1
  unfold K
  norm_num
  field_simp
  ring

variable {μ l x r t p b : ℝ}

theorem K_anti (hm : 0 ≤ μ) (hl : 0 < l) (h : l ≤ r) : K μ r ≤ K μ l := by
  unfold K
  gcongr

theorem mvt (f d : ℝ → ℝ) (h : ∀ x, 0 < x → HasDerivAt f (d x) x)
    (hl : 0 < l) (hr : l < r) : ∃ z ∈ Ioo l r, f r - f l = d z * (r-l) := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f d hr
    (fun x hx => (h x (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => h x (hl.trans hx.1))
  exact ⟨z,hz,((eq_div_iff (by linarith : r-l ≠ 0)).mp e).symm⟩

theorem dMono (hm : 0 ≤ μ) (hl : 0 < l) (hr : l ≤ r) (hk : 0 ≤ K μ r) :
    J' μ l ≤ J' μ r := by
  rcases hr.eq_or_lt with e|h
  · exact e ▸ le_rfl
  obtain ⟨z,hz,e⟩ := mvt _ _ (fun _ => J'_deriv μ) hl h
  have kp := hk.trans (K_anti hm (hl.trans hz.1) hz.2.le)
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (div_nonneg kp (by positivity)) (sub_nonneg.mpr hr))

theorem dAnti (hm : 0 ≤ μ) (hl : 0 < l) (hr : l ≤ r) (hk : K μ l ≤ 0) :
    J' μ r ≤ J' μ l := by
  rcases hr.eq_or_lt with e|h
  · exact e ▸ le_rfl
  obtain ⟨z,hz,e⟩ := mvt _ _ (fun _ => J'_deriv μ) hl h
  have kp := (K_anti hm hl hz.1.le).trans hk
  exact sub_nonpos.mp (e.symm ▸ mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg kp (by positivity)) (sub_nonneg.mpr hr))

theorem tan_below (hm : 0 ≤ μ) (hx : 0 < x) (ht : 0 < t)
    (kx : 0 ≤ K μ x) (kt : 0 ≤ K μ t) : tangent μ t x ≤ J μ x := by
  unfold tangent
  rcases lt_trichotomy x t with h|e|h
  · obtain ⟨z,hz,e⟩ := mvt _ _ (fun _ => J_deriv μ) hx h
    nlinarith [mul_le_mul_of_nonneg_right (dMono hm (hx.trans hz.1) hz.2.le kt)
      (sub_nonneg.mpr h.le)]
  · rw [e]; simp
  · obtain ⟨z,hz,e⟩ := mvt _ _ (fun _ => J_deriv μ) ht h
    have kz := kx.trans (K_anti hm (ht.trans hz.1) hz.2.le)
    nlinarith [mul_le_mul_of_nonneg_right (dMono hm ht hz.1.le kz) (sub_nonneg.mpr h.le)]

theorem chord_below (hm : 0 ≤ μ) (hl : 0 < l) (kl : K μ l ≤ 0)
    (a : b+p*l ≤ J μ l) (c : b+p*r ≤ J μ r) (lx : l ≤ x) (xr : x ≤ r) :
    b+p*x ≤ J μ x := by
  rcases lx.eq_or_lt with e|e
  · exact e ▸ a
  rcases xr.eq_or_lt with f|f
  · exact f.symm ▸ c
  obtain ⟨u,hu,eu⟩ := mvt _ _ (fun _ => J_deriv μ) hl e
  obtain ⟨v,hv,ev⟩ := mvt _ _ (fun _ => J_deriv μ) (hl.trans e) f
  have hd := dAnti hm (hl.trans hu.1) (hu.2.trans hv.1).le ((K_anti hm hl hu.1.le).trans kl)
  rcases le_total p (J' μ u) with h|h
  · nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr lx)]
  · nlinarith [mul_le_mul_of_nonneg_right (hd.trans h) (sub_nonneg.mpr xr)]

theorem linear_between {q a : ℝ} (lx : l ≤ x) (xr : x ≤ r)
    (h1 : b+p*l ≤ a+q*l) (h2 : b+p*r ≤ a+q*r) : b+p*x ≤ a+q*x := by
  rcases le_total p q with h|h
  · nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr lx)]
  · nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr xr)]

theorem supports (hm : 0 ≤ μ) (hl : 0 < l) (ht : 0 < t)
    (kl : 0 ≤ K μ l) (kt : 0 ≤ K μ t)
    (a : b+p*l ≤ tangent μ t l) (c : b+p*r ≤ tangent μ t r)
    (d : b+p*r ≤ J μ r) (lx : l ≤ x) (xr : x ≤ r) : b+p*x ≤ J μ x := by
  have z (y : ℝ) (ly : l ≤ y) (yr : y ≤ r) (ky : 0 ≤ K μ y) : b+p*y ≤ J μ y := by
    refine le_trans ?_ (tan_below hm (hl.trans_le ly) ht ky kt)
    unfold tangent at *
    simp only [mul_sub,← add_sub_assoc] at *
    rw [add_sub_right_comm] at a c ⊢
    exact linear_between ly yr a c
  rcases le_total 0 (K μ x) with kx|kx
  · exact z x lx xr kx
  obtain ⟨y,hy,e⟩ := intermediate_value_Icc' lx
    (f := K μ) (by unfold K; fun_prop) (show (0:ℝ) ∈ Icc (K μ x) (K μ l) from ⟨kx,kl⟩)
  exact chord_below hm (hl.trans_le hy.1) e.le (z y hy.1 (hy.2.trans xr) e.ge) d hy.2 xr

end LJ.Screen
end
