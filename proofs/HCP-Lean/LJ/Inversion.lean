import LJ.DoubleCell

/-! Bravais sets are point-reflection invariant at every atom. The HCP hole prevents that symmetry. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 2400000


theorem reflection_norm (x y z : E) :
    ‖x-z+(y-z)‖^2 = 2*(dist x z^2+dist y z^2)-dist x y^2 := by
  have h := parallelogram_law_with_norm ℝ (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at h
  simp only [dist_eq_norm_sub]
  linarith

theorem reflect_map (g : E ≃ᵢ E) (x z : E) :
    g (z+z-x) = g z+g z-g x := by
  have b := reflection_norm (g x) (g (z+z-x)) (g z)
  rw [g.dist_eq,g.dist_eq,g.dist_eq,← reflection_norm,
      show x-z+(z+z-x-z) = 0 by abel,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at b
  have k := norm_eq_zero.mp (sq_eq_zero_iff.mp b)
  calc
    _ = g z+g z-g x + (g x-g z+(g (z+z-x)-g z)) := by abel
    _ = _ := by rw [k,add_zero]

theorem IsBravais.reflect {X : Set E} (p : IsBravais X) {x z : E}
    (hx : x ∈ X) (hz : z ∈ X) : z+z-x ∈ X := by
  obtain ⟨L,u,_,rfl⟩ := p
  change z+z-x-u ∈ L
  rw [show z+z-x-u=(z-u)+(z-u)-(x-u) by abel]
  exact L.sub_mem (L.add_mem hz hz) hx

theorem hole_lacks_opposite (a h : Pos) : -(H a h).d ∉ (H a h).points := by
  rintro ⟨⟨b,n⟩,t⟩
  let B := (H a h).B
  have e : (H a h).d = B hole := rfl
  cases b
  · rw [Cell.pt_false,e,← map_neg] at t
    have q : z n = -hole := B.injective t
    have l : (n.1:ℝ) = -(1/3) := by simpa [z,hole] using congrFun q 0
    have f : (3:ℤ)*n.1 = -1 := by exact_mod_cast (show (3:ℝ)*n.1 = -1 by linarith)
    omega
  rw [Cell.pt_true,e,← map_neg] at t
  change B (z n) + B hole = B (-hole) at t
  rw [← map_add] at t
  have l : (n.1:ℝ)+1/3 = -(1/3) := by simpa [z,hole] using congrFun (B.injective t) 0
  have f : (3:ℤ)*n.1 = -2 := by exact_mod_cast (show (3:ℝ)*n.1 = -2 by linarith)
  omega

theorem IsBravais.not_hcp {X : Set E} (p : IsBravais X) (a h : Pos) (g : E ≃ᵢ E) :
    g '' X ≠ (H a h).points := by
  intro e
  have c : 0 ∈ g '' X := e.symm ▸ (show 0 ∈ (H a h).points from ⟨origin,Cell.pt_origin _⟩)
  have d : (H a h).d ∈ g '' X := by
    rw [e]; exact ⟨(true,0),by simp⟩
  obtain ⟨z,hz,k⟩ := c
  obtain ⟨x,hx,q⟩ := d
  apply hole_lacks_opposite a h
  rw [← e]
  exact ⟨_,p.reflect hx hz,by rw [reflect_map,q,k];simp⟩

theorem strict_bravais_of_wins {a h : Pos} (w : Wins a h) {X : Set E} (p : IsBravais X)
    {x : E} (hx : x ∈ X) : (H a h).energy < energyAt X x := by
  obtain ⟨_,l,e⟩ := (set_wins_iff a h).mpr w X p.two_site x hx
  rw [Cell.at_zero] at l e
  refine l.lt_of_ne fun k => ?_
  obtain ⟨g,hg⟩ := e.mp k.symm
  exact p.not_hcp a h g hg

end LJ
end
