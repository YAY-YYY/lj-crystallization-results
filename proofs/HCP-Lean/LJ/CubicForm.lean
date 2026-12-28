import LJ.EvenLattice

/-! Removal of the odd terms of the FCC first variation by central inversion. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


namespace Cubic

def X (m : Kind) (p : Point) : ℝ :=
  if m = .sq then ((p.a:ℝ)+p.b)/2 else ((p.b:ℝ)-p.a)/2
def Y (m : Kind) (p : Point) : ℝ :=
  if m = .sq then ((p.a:ℝ)-p.b)/2 else (2*(p.d:ℝ)-p.a-p.b)/6
def Z (m : Kind) (p : Point) : ℝ :=
  if m = .sq then (p.d:ℝ) else ((p.a:ℝ)+p.b+p.d)/2

def form (m : Kind) (v : Dev) (p : Point) :=
  v.t*(X m p^2+κ m*Y m p^2-c m*Z m p^2)+v.l*Z m p^2+
    v.f*(X m p^2-κ m*Y m p^2)+2*κ m*v.g*X m p*Y m p+
    2*Z m p*(v.a*X m p+κ m*v.b*Y m p)

def oddPart (m : Kind) (v : Dev) (p : Point) :=
  2*(v.p*X m p+κ m*v.q*Y m p)+2*Z m p*v.r

variable {m : Kind}

theorem project (h : m ≠ .aba) (s : Site) :
    X m (encode m s) = x m s ∧ Y m (encode m s) = y m s ∧ Z m (encode m s) = layer s := by
  cases m
  · contradiction
  · simp [encode,triangular,X,Y,Z,x,y,i,j,shift,bit_eq,layer]
    constructor <;> (try constructor) <;> ring
  simp [encode,square,X,Y,Z,x,y,i,j,shift,bit_eq,layer]
  try constructor
  all_goals ring

theorem mapped (h : m ≠ .aba) (v : Dev) (p : Point) :
    drive m FCC.X FCC.X v ((encode m).symm p) =
      slope (FCC.X*norm p)*
        (form m v p+flag ((encode m).symm p)*oddPart m v p) := by
  obtain ⟨s,rfl⟩ := (encode m).surjective p
  obtain ⟨u,w,z⟩ := project h s
  rw [Equiv.symm_apply_apply,drive,Q_eq,encode_norm h,form,oddPart,u,w,z,D,ρ]
  ring

theorem proj_minus (m : Kind) (p : Point) : X m (minus p) = -X m p ∧
    Y m (minus p) = -Y m p ∧ Z m (minus p) = -Z m p := by
  by_cases h : m = .sq <;> simp [X,Y,Z,minus,h] <;> constructor <;> (try constructor) <;> ring

theorem mapped_two (h : m ≠ .aba) (v : Dev) (p : Point) :
    two minus (drive m FCC.X FCC.X v ∘ (encode m).symm) p =
      slope (FCC.X*norm p)*form m v p := by
  obtain ⟨u,w,z⟩ := proj_minus m p
  simp only [two,Function.comp_apply,mapped h,minus_flag,minus_norm,form,oddPart,u,w,z]
  ring

end Cubic

end LJ.Rigid
end
