import LJ.Edge.Taylor

/-! Exact integer certification of one supporting line for the circle average. -/
namespace LJ.Edge.Slope
open Real

def width : ℕ := 1048576
def unit : ℕ := 100000000000000
def den : ℕ := unit * width
def angleNum (j : ℕ) := 314159265358979 * min j (width-j)

def num (x y : ℤ) : ℤ :=
  1307674368000*x*y^14 - 217945728000*x^3*y^12 + 10897286400*x^5*y^10 -
  259459200*x^7*y^8 + 3603600*x^9*y^6 - 32760*x^11*y^4 + 210*x^13*y^2 - x^15

theorem num_eq (x y : ℤ) (hy : 0 < y) :
    (num x y:ℝ) = lower ((x:ℝ)/y) * (1307674368000 * (y:ℝ)^15) := by
  have hp : (0:ℝ) < y := Int.cast_pos.mpr hy
  unfold num lower
  push_cast
  field_simp
  ring

def check (j v : ℕ) := decide (j ≤ width) &&
  decide ((v:ℤ) * 314159265358980 * (1307674368000 * (den:ℤ)^15)
    ≤ (unit:ℤ)^2 * num (angleNum j) den)

noncomputable def frac (j : ℕ) : ℝ := (j:ℝ)/width
noncomputable def rate (v : ℕ) : ℝ := (v:ℝ)/unit

theorem angle_eq {j : ℕ} (hj : j ≤ width) :
    (angleNum j:ℝ)/den = piLow * min (frac j) (1-frac j) := by
  have h : 0 < (width:ℝ) := by norm_num [width]
  have hh : 1 - frac j = ((width:ℝ)-j)/width := by
    rw [sub_div,div_self h.ne',frac]
  rw [hh,frac,min_div_div_right h.le,angleNum,den,Nat.cast_mul,Nat.cast_min,Nat.cast_sub hj]
  norm_num [unit,width,piLow]
  ring

theorem sound {j v : ℕ} (h : check j v = true) :
    0 ≤ frac j ∧ frac j ≤ 1 ∧ 0 ≤ rate v ∧ rate v ≤ sin (π * frac j) / π := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw : (0:ℝ) < width := by norm_num [width]
  have hu : (0:ℝ) < unit := by norm_num [unit]
  have hd : (0:ℝ) < den := by norm_num [den,unit,width]
  have ha : 0 ≤ frac j := by unfold frac; positivity
  have hb : frac j ≤ 1 := (div_le_one hw).mpr (by exact_mod_cast h.1)
  have hc : 0 ≤ rate v := by unfold rate; positivity
  refine ⟨ha,hb,hc,rational_lower ha hb hc ?_⟩
  have he := (Int.cast_le (R:=ℝ)).mpr h.2
  rw [Int.cast_mul (↑unit ^ 2),num_eq _ _ (by norm_num [den,unit,width])] at he
  push_cast at he
  rw [angle_eq h.1] at he
  have hm : 0 < 1307674368000 * (den:ℝ)^15 := by positivity
  rw [← mul_assoc ((unit:ℝ)^2)] at he
  have he' := le_of_mul_le_mul_right he hm
  unfold rate piHigh
  rw [div_mul_eq_mul_div,div_le_iff₀ hu]
  norm_num [unit] at he' ⊢
  linarith only [he']

end LJ.Edge.Slope
