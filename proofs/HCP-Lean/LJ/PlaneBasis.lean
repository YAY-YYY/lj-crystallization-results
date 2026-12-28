import LJ.Frame

/-! Successive rounding, and saturation of the two-dimensional lattice. -/
noncomputable section
namespace LJ

theorem discrete_round (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ i : ℤ, -a/2 ≤ x - a*i ∧ x - a*i ≤ a/2 := by
  let i := ⌊x/a+1/2⌋
  have h : (i:ℝ) ≤ x/a + 1/2 := Int.floor_le _
  have e : x/a + 1/2 < i+1 := Int.lt_floor_add_one _
  have h₁ := (le_div_iff₀ ha).mp (show (i:ℝ)-1/2 ≤ x/a by linarith)
  have h₂ := (div_lt_iff₀ ha).mp (show x/a < (i:ℝ)+1/2 by linarith)
  exact ⟨i,by linarith,by linarith⟩

theorem Plane.rounding (P : Plane) (x : E) :
    ∃ i j : ℤ, (x 0 - (P.a*i+P.c*j))^2 + (x 1-P.b*j)^2 ≤ (P.a^2+P.b^2)/4 := by
  obtain ⟨j,hj,hj'⟩ := discrete_round (x 1) P.bp
  obtain ⟨i,hi,hi'⟩ := discrete_round (x 0 - P.c*j) P.ap
  refine ⟨i,j,?_⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hi'),
    mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hj')]

theorem Plane.coverBound (P : Plane) : (P.a^2+P.b^2)/4 ≤ (6137:ℝ)/10000 := by
  nlinarith [P.ah,P.bh,P.ap,sq_nonneg P.c]

namespace Frame
variable {C : Cell} (F : Frame C)

def L : Z3 →+ E where
  toFun n := F.G (C.lat n)
  map_zero' := by simp
  map_add' := by intros; simp

theorem inj : Function.Injective F.L := F.G.injective.comp C.lat_inj

theorem norm_L (n : Z3) : ‖F.L n‖ = ‖C.lat n‖ := F.G.norm_map _

def ij (i j : ℤ) : Z3 := i • F.u + j • F.v

theorem L_ij (i j : ℤ) :
    F.L (F.ij i j) = xyz (F.P.a*i+F.P.c*j) (F.P.b*j) 0 := by
  rw [ij,map_add,map_zsmul,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,← Int.cast_smul_eq_zsmul ℝ]
  change (i:ℝ) • F.G (C.lat F.u) + (j:ℝ) • F.G (C.lat F.v) = _
  rw [F.first,F.other]
  ext k
  fin_cases k <;> simp [mul_comm]

@[simp] theorem L_ij_z (i j : ℤ) : F.L (F.ij i j) 2 = 0 := by rw [L_ij,xyz₂]

theorem ij_inj {i j k l : ℤ} (e : F.ij i j = F.ij k l) : i = k ∧ j = l := by
  have h := congrArg F.L e
  rw [L_ij,L_ij] at h
  have hj : (j:ℝ) = l := mul_left_cancel₀ F.P.bp.ne' (congrArg (fun p : E => p 1) h)
  have hi : F.P.a*i+F.P.c*j = F.P.a*k+F.P.c*l := congrArg (fun p : E => p 0) h
  rw [hj] at hi
  have he := mul_left_cancel₀ F.P.ap.ne' (add_right_cancel hi)
  exact ⟨by exact_mod_cast he,by exact_mod_cast hj⟩

theorem close (x : E) :
    ∃ i j : ℤ, ‖x-F.L (F.ij i j)‖^2 ≤ 6137/10000 + (x 2)^2 := by
  obtain ⟨i,j,h⟩ := F.P.rounding x
  refine ⟨i,j,?_⟩
  rw [xyz_sq, L_ij]
  simp only [PiLp.sub_apply,xyz₀,xyz₁,xyz₂,sub_zero]
  exact add_le_add_right (h.trans F.P.coverBound) _

theorem base (w : Z3) (hw : F.L w 2 = 0) : ∃ i j, w = F.ij i j := by
  obtain ⟨i,j,he⟩ := F.close (F.L w)
  refine ⟨i,j,?_⟩
  by_contra h
  have hd := F.packed.same_sep (sub_ne_zero.mpr h)
  rw [← map_sub,norm_L,hw] at he
  nlinarith

end Frame
end LJ
end
