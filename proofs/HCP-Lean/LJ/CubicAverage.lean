import LJ.CubicForm

/-! Averaging the signed permutations reduces the FCC quadratic form to its radial part. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


namespace Cubic

def axes (m : Kind) (v : Dev) (p : Point) : ℝ :=
  if m = .sq then
    (v.t+v.g)/2*(p.a:ℝ)^2 + (v.t-v.g)/2*(p.b:ℝ)^2 + (v.l-v.t/2)*(p.d:ℝ)^2
  else
    ((v.t+v.l)/4+v.f/6+(v.g-v.a-v.b)/2)*(p.a:ℝ)^2 +
    ((v.t+v.l)/4+v.f/6+(-v.g+v.a-v.b)/2)*(p.b:ℝ)^2 +
    ((v.t+v.l)/4-v.f/3+v.b)*(p.d:ℝ)^2

def coeff (m : Kind) (v : Dev) :=
  if m = .sq then (v.t+2*v.l)/3 else (v.t+v.l)/2

def average (f : Point → ℝ) := three cycle (two flipB (two flipA (two minus f)))

theorem axes_eq (m : Kind) (v : Dev) (p : Point) :
    two flipB (two flipA (form m v)) p = axes m v p := by
  by_cases h : m = .sq <;>
    simp [two,form,axes,c,κ,X,Y,Z,flipB,flipA,h] <;> ring

theorem coeff_eq (m : Kind) (v : Dev) (p : Point) :
    three cycle (axes m v) p = coeff m v*norm p := by
  by_cases h : m = .sq <;> simp [three,axes,cycle,coeff,norm,h] <;> ring

theorem axes_drive {m : Kind} (h : m ≠ .aba) (v : Dev) (p : Point) :
    two flipB (two flipA (two minus (drive m FCC.X FCC.X v ∘ (encode m).symm))) p =
      slope (FCC.X*norm p)*axes m v p := by
  rw [← axes_eq,funext (mapped_two h v)]
  simp only [two,flipB_norm,flipA_norm]
  ring

theorem average_drive {m : Kind} (h : m ≠ .aba) (v : Dev) (p : Point) :
    average (drive m FCC.X FCC.X v ∘ (encode m).symm) p =
      coeff m v*(slope (FCC.X*norm p)*norm p) := by
  rw [average,three,axes_drive h,axes_drive h,axes_drive h,cycle_norm,cycle_norm,
    cycle_norm,← mul_add,← mul_add,mul_div_assoc]
  change slope _ * three cycle (axes m v) p = _
  rw [coeff_eq];ring

end Cubic

end LJ.Rigid
end
