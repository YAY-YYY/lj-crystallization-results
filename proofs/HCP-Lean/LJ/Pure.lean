import LJ.Displacement

/-! Zero nearest-neighbour strain eliminates all internal shifts and fixes the planar metric. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open scoped RealInnerProductSpace

theorem strain_zero {m : Kind} {v : Dev} (h : Controlled m v) (a : N m v = 0) :
    v.t=0 ∧ v.l=0 ∧ v.f=0 ∧ v.g=0 ∧ aSq m v=0 ∧ v.u=0 := by
  have p := coarse m v
  rw [a] at p
  unfold hSq at p
  have q := mul_nonneg (κ_pos m).le (sq_nonneg v.g)
  have f := a_pos m v
  have e := p_pos m v
  have u := sq_nonneg v.t
  have b := sq_nonneg v.l
  have c := sq_nonneg v.f
  have r := sq_nonneg v.r
  have g : κ m*v.g^2 = 0 := by linarith only [p,q,f,e,u,b,c,r]
  refine ⟨?_,?_,?_,sq_eq_zero_iff.mp ((mul_eq_zero.mp g).resolve_left (κ_pos m).ne'),
    by linarith only [p,q,f,e,u,b,c,r],by linarith only [a,h.u,h.upos]⟩
  all_goals apply sq_eq_zero_iff.mp; linarith only [p,q,f,e,u,b,c,r]

namespace Chart

variable {B : Chart} {m : Kind} {X L : ℝ}

theorem fixed (r : Range m X L) (a : N m (B.strain m X L) = 0) :
    ‖B.U‖^2 = X ∧ ‖B.V‖^2 = κ m*X ∧ B.V 0 = 0 ∧
    B.T 0 = 0 ∧ B.T 1 = 0 ∧ B.T 2^2 = L-c m*X ∧ B.W = 0 := by
  have d : Small m (B.strain m X L) := by unfold Small; rw [a]; norm_num
  obtain ⟨t,l,f,g,b,u⟩ := strain_zero (controlled r d) a
  have o := B.UV m X L
  rw [g,xyz_inner,B.u₁,B.u₂,mul_zero,zero_mul,zero_mul,add_zero,add_zero] at o
  have e := (mul_eq_zero.mp o).resolve_left B.u₀.ne'
  have y : ‖flat B.T‖^2 ≤ 5/4*aSq m (B.strain m X L) := dual_bound r d B.T
  rw [b,mul_zero] at y
  have z := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm y (sq_nonneg _)))
  have t₀ : B.T 0 = 0 := congrArg (fun v : E => v 0) z
  have t₁ : B.T 1 = 0 := congrArg (fun v : E => v 1) z
  have w : B.W = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp u)
  refine ⟨?_,?_,e,t₀,t₁,?_,w⟩
  · rw [B.U_sq m X L,t,f];ring
  · rw [B.V_sq m X L,t,f];ring
  change ‖B.T‖^2+‖B.W‖^2-L+c m*X+c m*(B.strain m X L).t=0 at l
  rw [t,w,xyz_sq,t₀,t₁,norm_zero] at l
  linarith

end Chart

end LJ.Rigid
end
