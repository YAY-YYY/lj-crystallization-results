import LJ.Pure
import LJ.Hexagonal
import LJ.Orient
import LJ.Coordinates

/-! Rigidity at equality recovers the entire scaled HCP point set, including the second coset. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


theorem hex_perfect {p : Pos × Pos} (hp : BestHCP p) {B : Chart}
    (h : N .aba (B.strain .aba (XH p) (LH p)) = 0) (s : Site) :
    B.site .aba s = (LJ.H p.1 p.2).pt s := by
  obtain ⟨u,v,v₀,t₀,t₁,t₂,w⟩ := Chart.fixed (hex_range hp) h
  have e : B.U 0 = p.1.val := by
    apply (sq_eq_sq₀ B.u₀.le p.1.property.le).mp
    simpa [xyz_sq,B.u₁,B.u₂,XH] using u
  have g : B.V 1 = Real.sqrt 3*p.1.val := by
    apply (sq_eq_sq₀ B.v₁.le (mul_nonneg (Real.sqrt_nonneg _) p.1.property.le)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    simpa [xyz_sq,v₀,B.v₂,κ,XH] using v
  have z : B.T 2 = p.1.val*p.2.val := by
    apply (sq_eq_sq₀ (by linarith [B.t₂]) (mul_nonneg p.1.property.le p.2.property.le)).mp
    rw [t₂,LH,XH]
    simp [c];ring
  rw [LJ.H,Cell.pt_scale,hcp_pt]
  ext k
  fin_cases k <;> simp [Chart.site,w,v₀,t₀,t₁,z,g,e,B.v₂,B.u₁,B.u₂,
    x,y,i,j,shift,rowX,rowY] <;> ring

theorem congruent_of_zero {p : Pos × Pos} (hp : BestHCP p) {S : Stack} {C : Cell}
    (r : S.Represents C) {b : Bool}
    (h : N .aba ((chart S b .aba).strain .aba (XH p) (LH p)) = 0) :
    C.Congruent (LJ.H p.1 p.2) := by
  obtain ⟨G,e,g⟩ := actual_rep r b
  rw [Cell.Congruent.iff_relabel]
  refine ⟨G.toIsometryEquiv,e.symm,fun s => ?_⟩
  rw [← hex_perfect hp h,chart_site,g,e.apply_symm_apply]
  rfl

end LJ.Rigid
end
