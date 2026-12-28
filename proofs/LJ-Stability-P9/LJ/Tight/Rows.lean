import LJ.Tight.Probe

/-! A compact representation of rational probes. Length unit 10⁻⁶. -/
namespace LJ.Stability.Bond.Refined.Cert
open Finset
open scoped Classical RealInnerProductSpace

def S : ℤ := 1000000
def D : ℤ := 763000
def A : ℤ := 539441
def C : ℤ := 223559
def O : ℤ := 7000000
def T : ℤ := 768*A^2*10^28
def G : ℤ := 768*A^2*10^18*190129699695

structure Row where
  R : ℤ
  u : ℤ
  v : ℤ
  w : ℤ

def valid (p : Row) : Bool :=
  A ≤ p.R && 0 < p.u && |p.v| ≤ p.u + p.w &&
  (3*p.w ≤ |p.v| || p.v^2 ≤ 3*p.w*(2*p.u-p.w))

theorem Sp : 0 < (S:ℝ) := by norm_num [S]
theorem Dp : 0 < (D:ℝ) := by norm_num [D]
theorem Tp : 0 < (T:ℝ) := by norm_num [T,A]
theorem geq : (G:ℝ) = (T:ℝ) * K := by norm_num [T,G,A,K]
theorem aeq : (A:ℝ) = (S:ℝ) * a := by norm_num [A,S,a]
theorem ceq : (C:ℝ) = (S:ℝ) * c := by norm_num [C,S,c]
theorem deq : (D:ℝ) = (S:ℝ) * d := by norm_num [D,S,d]
theorem oeq : (O:ℝ) = (S:ℝ) * 7 := by norm_num [O,S]

private theorem quad_low {A C B : ℝ} (hp : 0 < A) (he : B^2 ≤ 4*A*C) (κ : ℝ) :
    0 ≤ A*κ^2 - B*κ + C := by
  apply (mul_le_mul_iff_of_pos_left (show 0 < 4*A by positivity)).mp
  linarith only [sq_nonneg (2*A*κ - B),he]

theorem nonneg_wt {u v w : ℝ} (hu : 0 < u) (hv : |v| ≤ u+w)
    (hw : 3*w ≤ |v| ∨ v^2 ≤ 3*w*(2*u-w)) : GoodWeight (v/u) (w/u) := by
  intro t ht
  have h : 0 ≤ 3*w*t^2 + 2*v*t + (2*u-w) := by
    by_cases h1 : 3*w ≤ |v|
    · have ha := abs_nonneg t
      have h2 : 3*w*(1+|t|) ≤ 2*|v| := by
        linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1+|t| by positivity),
          mul_le_mul_of_nonneg_left ht (abs_nonneg v)]
      have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr ht)
      have h4 := neg_abs_le (v*t)
      rw [abs_mul] at h4
      have h5 := congrArg (3*w * ·) (sq_abs t)
      linear_combination h3 + 2*h4 + 2*hv + h5
    · have hp : 0 < 3*w := lt_of_le_of_lt (abs_nonneg v) (lt_of_not_ge h1)
      have he : (-2*v)^2 ≤ 4*(3*w)*(2*u-w) := by linarith only [hw.resolve_left h1]
      linarith only [quad_low hp he t]
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*u by positivity)).mp
  rw [mul_zero]
  have he : 2*u*wt (v/u) (w/u) t = 3*w*t^2 + 2*v*t + (2*u-w) := by
    unfold wt p₂
    field_simp
    ring
  rw [he]
  exact h

theorem valid_spec {p : Row} (hp : valid p = true) :
    a ≤ (p.R:ℝ)/S ∧ 0 < (p.u:ℝ) ∧
    GoodWeight ((p.v:ℝ)/p.u) ((p.w:ℝ)/p.u) := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hr,hu⟩,hv⟩,hw⟩ := hp
  refine ⟨?_,Int.cast_pos.mpr hu,nonneg_wt (Int.cast_pos.mpr hu) ?_ ?_⟩
  · rw [le_div_iff₀ Sp,mul_comm,← aeq]
    exact_mod_cast hr
  · exact_mod_cast hv
  · exact_mod_cast hw

end LJ.Stability.Bond.Refined.Cert
