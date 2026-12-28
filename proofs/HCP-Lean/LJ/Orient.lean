import LJ.Rigid

/-! Aligning the upper layer and changing a lower square hole by an integer translation. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


def kind (S : Stack) (sq : Bool) : Kind :=
  if sq then .sq else if S.A.flip = S.B.flip then .aba else .abc

def extra (S : Stack) (sq : Bool) : ℤ :=
  if S.A.flip = S.B.flip then 0 else if sq then 1 else 0

def signXY (b : Bool) : E ≃ₗᵢ[ℝ] E where
  toFun v := xyz (sgn b*v 0) (sgn b*v 1) (v 2)
  invFun v := xyz (sgn b*v 0) (sgn b*v 1) (v 2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' t v := by ext i; fin_cases i <;> simp <;> ring
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [xyz_sq,xyz_sq v]
    simp [mul_pow]

theorem flip_apply (b : Bool) (v : E) :
    signXY b v = xyz (sgn b*v 0) (sgn b*v 1) (v 2) := rfl

def signZ (b : Bool) (x : ℤ) := if b then -x else x

theorem signZ_eq (b : Bool) (x : ℤ) : (signZ b x:ℝ) = sgn b*x := by
  cases b <;> simp [signZ,sgn]

def adjust (S : Stack) (sq : Bool) : Equiv.Perm Site where
  toFun s := (s.1,signZ S.A.flip (s.2.1-s.2.2.2*extra S sq),
    signZ S.A.flip (s.2.2.1-s.2.2.2*extra S sq),s.2.2.2)
  invFun s := (s.1,signZ S.A.flip s.2.1+s.2.2.2*extra S sq,
    signZ S.A.flip s.2.2.1+s.2.2.2*extra S sq,s.2.2.2)
  left_inv := by
    rintro ⟨b,i,j,k⟩
    cases h : S.A.flip <;> simp [signZ,h]
  right_inv := by
    rintro ⟨b,i,j,k⟩
    cases h : S.A.flip <;> simp [signZ,h]

def top (S : Stack) := xyz (S.A.X S.P) (S.A.Y S.P) S.A.g

def low (S : Stack) (sq : Bool) :=
  if S.A.flip = S.B.flip then xyz (S.B.X S.P) (S.B.Y S.P) (-S.B.g)
  else S.P.point (extra S sq) (extra S sq) + xyz (-S.B.X S.P) (-S.B.Y S.P) (-S.B.g)

def actual (S : Stack) (sq : Bool) (s : Site) : E :=
  S.P.point s.2.1 s.2.2.1 + (s.2.2.2:ℝ) • (top S-low S sq) + flag s • top S

theorem adjust_point (S : Stack) (sq : Bool) (s : Site) :
    actual S sq s = signXY S.A.flip (S.pt (adjust S sq s)) := by
  rcases s with ⟨b,i,j,k⟩
  cases b <;> cases h : S.A.flip <;> cases g : S.B.flip <;> ext u <;> fin_cases u <;>
    simp [actual,top,low,Stack.pt,Stack.period,Plane.point,Cap.vec,adjust,
      signZ,flip_apply,sgn,flag,h,g,extra,-mul_ite,-ite_mul] <;> ring

theorem actual_rep {S : Stack} {C : Cell} (r : S.Represents C) (sq : Bool) :
    ∃ (G : E ≃ₗᵢ[ℝ] E) (e : Equiv.Perm Site), ∀ s, actual S sq s = G (C.pt (e s)) := by
  obtain ⟨g,e,h⟩ := r
  refine ⟨g.trans (signXY S.A.flip),(adjust S sq).trans e,fun s => ?_⟩
  rw [adjust_point,h]
  rfl

end LJ.Rigid
end
