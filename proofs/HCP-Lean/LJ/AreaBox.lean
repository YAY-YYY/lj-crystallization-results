import LJ.CoverBox

/-! Area and one-dimensional projection coefficients throughout a search box. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

def delta (v : R6) := area4 v/(4*G)
def lam (v : R6) := (v.x-v.d^2/(4*v.x))/G
def rem (v : R6) := 409/(100000*(lam v)^3)

variable {B : Box} {v : R6} {h u w : ℝ}

theorem Valid.area_pos (a : Valid v h u w) : 0 < area4 v := a.signs.2.2.2.2.2.2.2.2
theorem Valid.delta_pos (a : Valid v h u w) : 0 < delta v :=
  div_pos a.area_pos (mul_pos (by norm_num) gp)

theorem Valid.lam_pos (a : Valid v h u w) : 0 < lam v := by
  have hx := a.signs.1
  refine div_pos (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr ?_)) gp
  nlinarith [a.dx,a.dl]

theorem Inside.area (i : Inside B v) :
    (d4 B.l B.r:ℝ) ≤ area4 v ∧ area4 v ≤ (d4 B.r B.l:ℝ) := by
  obtain ⟨xl,xr⟩ := i.x
  obtain ⟨yl,yr⟩ := i.y
  obtain ⟨dl,dr⟩ := i.d
  have x0 : 0 ≤ v.x := le_trans (by positivity) xl
  have y0 : 0 ≤ v.y := le_trans (by positivity) yl
  have d0 : 0 ≤ v.d := le_trans (by positivity) dl
  unfold d4 area4
  push_cast
  constructor <;> gcongr

theorem Inside.delta (i : Inside B v) (a : Valid v h u w) :
    Within B.dl B.dr (delta v) := by
  have h : 0 < ((4*(G:ℤ):ℤ):ℝ) := by push_cast; exact mul_pos (by norm_num) gp
  have h1 := div_le (d4 B.l B.r) _ h
  have h2 := ceil_div (d4 B.r B.l) _ h
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at h1 h2
  have p := mul_pos (by norm_num : (0:ℝ) < 4) gp
  exact ⟨toNat_le (h1.trans (div_le_div_of_nonneg_right i.area.1 p.le)) a.delta_pos.le,
    le_toNat ((div_le_div_of_nonneg_right i.area.2 p.le).trans h2)⟩

theorem Inside.plane (i : Inside B v) : (dPlane B).atV v ≤ 4*area4 v := by
  unfold dPlane Lin.atV area4
  dsimp only
  push_cast
  linarith only [mul_nonneg (sub_nonneg.mpr i.x.1) (sub_nonneg.mpr i.y.1),
    mul_nonneg (sub_nonneg.mpr i.x.2) (sub_nonneg.mpr i.y.2),
    mul_nonneg (sub_nonneg.mpr i.d.1) (sub_nonneg.mpr i.d.2)]

theorem Inside.omit (i : Inside B v) (a : Valid v h u w) (z : Positive B)
    (hgap : 0 < gap4 B) : (omitted B:ℝ) ≤ -(H:ℝ)*rem v := by
  have gap : 0 < (gap4 B:ℝ) := by exact_mod_cast hgap
  have hg := gp
  have hh := hp
  have hx := a.signs.1
  have hx0 : 0 < (B.l.x:ℝ) := by exact_mod_cast z.x
  have hl := a.lam_pos
  have e : (gap4 B:ℝ)/(4*B.l.x*G) ≤ lam v := by
    have k := div_le_div₀ (sq_nonneg (B.r.d:ℝ)) (pow_le_pow_left₀ a.dl i.d.2 2) (by positivity)
      (mul_le_mul_of_nonneg_left i.x.1 (by norm_num : (0:ℝ) ≤ 4))
    unfold lam gap4
    push_cast
    rw [show (4*(B.l.x:ℝ)^2-(B.r.d:ℝ)^2)/(4*B.l.x*G) =
      ((B.l.x:ℝ)-(B.r.d:ℝ)^2/(4*B.l.x))/G by field_simp;ring]
    exact div_le_div_of_nonneg_right (sub_le_sub i.x.1 k) hg.le
  unfold omitted
  refine (div_le _ _ (by push_cast; positivity)).trans ?_
  push_cast
  have p0 : 0 < (gap4 B:ℝ)/(4*B.l.x*G) := by positivity
  have e' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 409)
    (show 0 < 100000*((gap4 B:ℝ)/(4*B.l.x*G))^3 by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p0.le e 3) (by norm_num))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonpos_left e' (neg_nonpos.mpr hh.le))
  field_simp
  ring

end LJ.Screen
end
