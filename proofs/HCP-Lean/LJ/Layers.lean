import LJ.Cap
import LJ.Tight

/-! Exact layer coordinates. The equivalence is for the whole infinite point set. -/
noncomputable section
namespace LJ

structure Stack where
  P : Plane
  A : Cap
  B : Cap

namespace Stack
variable (S : Stack)
def period := S.A.vec S.P false - S.B.vec S.P true
def pt (s : Site) : E := S.P.point (s.2.1:ℝ) (s.2.2.1:ℝ) + (s.2.2.2:ℝ) • S.period +
  if s.1 then S.A.vec S.P false else 0

theorem period_z : S.period 2 = S.A.g + S.B.g := by simp [period,sgn]
theorem origin_eq : S.pt origin = 0 := by
  simp [pt,origin,Plane.point]
  ext i;fin_cases i <;> rfl

def Represents (C : Cell) : Prop :=
  ∃ (G : E ≃ₗᵢ[ℝ] E) (e : Equiv.Perm Site), ∀ s, S.pt s = G (C.pt (e s))

end Stack

namespace Frame
variable {C : Cell} {F : Frame C}

theorem Primitive.cap_pair (p : F.Primitive) :
    ∃ (A B : Cap) (t n : Z3), F.cross t = A.vec F.P false ∧ F.cross n = B.vec F.P true ∧
      F.alt (t-n) = F.alt p.w := by
  obtain ⟨k,hk,hk'⟩ := divide (F.G C.d 2) p.pos
  let w := -(k • p.w)
  have he : F.cross w 2 = F.G C.d 2 - k * F.alt p.w := by
    rw [cross,PiLp.add_apply]
    change F.alt _ + _ = _
    rw [show w = -(k • p.w) from rfl,map_neg,alt_int];ring
  have hf : F.cross (w-p.w) 2 = F.cross w 2 - F.alt p.w := by
    simp only [cross,map_sub,PiLp.add_apply,PiLp.sub_apply]
    change F.L w 2 - F.alt p.w + _ = _
    ring
  obtain ⟨A,i,j,ha⟩ := F.corner w false (by simp only [sgn, Bool.false_eq_true, if_false, one_mul,he];exact hk)
  obtain ⟨B,l,m,hb⟩ := F.corner (w-p.w) true (by simp only [sgn,if_true,hf,he];linarith)
  refine ⟨A,B,_,_,ha,hb,?_⟩
  simp

theorem Primitive.rep (p : F.Primitive) : ∃ S : Stack, S.Represents C := by
  obtain ⟨A,B,t,n,ha,hb,he⟩ := p.cap_pair
  let S : Stack := ⟨F.P,A,B⟩
  let q : F.Primitive := ⟨t-n,he.symm ▸ p.pos,fun m hm => he.trans_le (p.minimal m hm)⟩
  have hf : F.L q.w = S.period := by
    change F.L (t-n) = A.vec F.P false - B.vec F.P true
    rw [map_sub,← ha,← hb,cross,cross];abel
  let e : Equiv.Perm Site := Equiv.prodCongrRight fun b : Bool =>
    q.index.trans (Equiv.addRight (if b then t else 0))
  refine ⟨S,F.G,e,?_⟩
  rintro ⟨b,i,j,k⟩
  have ee : e (b,i,j,k) = (b,F.ij i j + k • q.w + (if b then t else 0)) := rfl
  rw [ee,Cell.pt,map_add]
  change S.pt (b,i,j,k) = F.L (F.ij i j + k • q.w + (if b then t else 0)) +
    F.G (if b then C.d else 0)
  rw [map_add,map_add,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,hf,L_ij]
  change F.L t + F.G C.d = S.A.vec S.P false at ha
  cases b
  · simp [Stack.pt,Plane.point,S]
  simp only [Stack.pt,if_true,add_assoc]
  rw [ha]
  rfl

theorem stack_of_tight (h : C.Tight) : ∃ S : Stack, S.Represents C := by
  obtain ⟨G⟩ := h.frame
  obtain ⟨w,hw,hw'⟩ := G.primitive
  exact (show G.Primitive from ⟨w,hw,hw'⟩).rep

end Frame
end LJ
end
