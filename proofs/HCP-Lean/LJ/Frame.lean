import LJ.Reduced
import Mathlib.Analysis.InnerProductSpace.Projection

/-! A well-conditioned planar coordinate frame constructed by two reflections. -/
noncomputable section
namespace LJ
open scoped RealInnerProductSpace

def xyz (x y z : ℝ) : E := !₂[x,y,z]
@[simp] theorem xyz₀ (x y z : ℝ) : xyz x y z 0 = x := rfl
@[simp] theorem xyz₁ (x y z : ℝ) : xyz x y z 1 = y := rfl
@[simp] theorem xyz₂ (x y z : ℝ) : xyz x y z 2 = z := rfl
@[simp] theorem xyz_eq (v : E) : xyz (v 0) (v 1) (v 2) = v := by
  ext i; fin_cases i <;> rfl

theorem xyz_sq (v : E) : ‖v‖^2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  simp

theorem xyz_inner (v w : E) : ⟪v,w⟫ = v 0*w 0 + v 1*w 1 + v 2*w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

theorem align_second (a : ℝ) (w : E) :
    ∃ (f : E ≃ₗᵢ[ℝ] E) (b : ℝ), 0 ≤ b ∧ f (xyz a 0 0) = xyz a 0 0 ∧ f w = xyz (w 0) b 0 := by
  let b := Real.sqrt (w 1 ^ 2 + w 2 ^ 2)
  let t := xyz (w 0) b 0
  have ht : ‖w‖ = ‖t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [xyz_sq w,xyz_sq t]
    simp only [t,xyz₀,xyz₁,xyz₂,b,Real.sq_sqrt (add_nonneg (sq_nonneg (w 1)) (sq_nonneg (w 2)))]
    ring
  let f := (Submodule.span ℝ {w-t})ᗮ.reflection
  refine ⟨f,b,Real.sqrt_nonneg _,?_,Submodule.reflection_sub ht⟩
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,xyz_inner]
  simp [t]

theorem align (u v : E) :
    ∃ (G : E ≃ₗᵢ[ℝ] E) (c b : ℝ), 0 ≤ b ∧ G u = xyz ‖u‖ 0 0 ∧ G v = xyz c b 0 := by
  let a := xyz ‖u‖ 0 0
  have e : ‖u‖ = ‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [xyz_sq a,a]
  let g := (Submodule.span ℝ {u-a})ᗮ.reflection
  have hg : g u = a := Submodule.reflection_sub e
  obtain ⟨f,b,hb,he,hf⟩ := align_second ‖u‖ (g v)
  exact ⟨g.trans f, g v 0, b, hb, (congrArg f hg).trans he, hf⟩

/-- Row vectors (a,0), (c,b). The positive row spacing is b. -/
structure Plane where
  a : ℝ
  c : ℝ
  b : ℝ
  al : 891/1000 < a
  ah : a ≤ 1080/1000
  bl : 77/100 < b
  bh : c^2+b^2 ≤ (1135/1000:ℝ)^2
  sorted : a^2 ≤ c^2+b^2
  cl : 0 ≤ c
  ch : 2*c ≤ a

namespace Plane
variable (P : Plane)

theorem ap : 0 < P.a := by linarith [P.al]
theorem bp : 0 < P.b := by linarith [P.bl]
theorem top : P.b ≤ 1135/1000 := by nlinarith [P.bh,sq_nonneg P.c]

def point (x y : ℝ) : E := xyz (P.a*x+P.c*y) (P.b*y) 0
def X : ℝ := P.a^2
def Y : ℝ := P.c^2+P.b^2
def D : ℝ := P.a*P.c
def area : ℝ := P.a*P.b

end Plane

structure Frame (C : Cell) where
  u : Z3
  v : Z3
  P : Plane
  G : E ≃ₗᵢ[ℝ] E
  packed : C.Packing
  red : C.Reduced u v
  first : G (C.lat u) = xyz P.a 0 0
  other : G (C.lat v) = xyz P.c P.b 0

theorem Cell.Tight.frame {C : Cell} (h : C.Tight) : Nonempty (Frame C) := by
  obtain ⟨u,v,hr⟩ := h.two
  obtain ⟨G,c,b,hb,e,f⟩ := align (C.lat u) (C.lat v)
  have he : ‖C.lat v‖^2 = c^2+b^2 := by
    rw [← G.norm_map (C.lat v),f,xyz_sq];simp
  have hi : ⟪C.lat u,C.lat v⟫ = ‖C.lat u‖*c := by
    rw [← G.inner_map_map,e,f,xyz_inner];simp
  have ha := h.same_sep hr.u0
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_right (hi ▸ hr.acute) (by linarith : 0 < ‖C.lat u‖)
  have hc' : 2*c ≤ ‖C.lat u‖ := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < ‖C.lat u‖)
    linarith [hr.reduced]
  have hs : ‖C.lat u‖^2 ≤ c^2+b^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hr.ordered 2).trans_eq he
  have ht : c^2+b^2 ≤ (1135/1000:ℝ)^2 :=
    he.symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) hr.next 2)
  have hbl : 77/100 < b := by
    nlinarith [pow_le_pow_left₀ (by positivity) hc' 2]
  exact ⟨u,v,⟨‖C.lat u‖,c,b,ha,hr.short,hbl,ht,hs,hc,hc'⟩,G,h.toPacking,hr,e,f⟩

end LJ
end
