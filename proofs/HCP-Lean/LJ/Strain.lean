import LJ.Neighbors

/-! The exact twelve-bond quadratic form and a positive diagonal lower estimate. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000

open Finset

theorem norm_sum (m : Kind) (v : Dev) :
    (∑ s ∈ nn m, D m v s ^ 2) = N m v := by
  rw [nn,List.sum_toFinset _ (nodup m)]
  cases m <;>
    simp [bonds,center,above,below,D,ρ,c,x,y,i,j,shift,κ,layer,flag,N,hSq,aSq,pSq] <;> ring

theorem sum_diff (m : Kind) (v : Dev) :
    (∑ s ∈ nn m, diff m v s ^ 2) = N m v := by
  rw [← norm_sum m v]
  exact sum_congr rfl fun _ h => by rw [nn_diff h]

def diag (m : Kind) (v : Dev) :=
  if m = .sq then 4*v.t^2+8*v.l^2+2*hSq m v+8*(aSq m v+pSq m v)+32*v.r^2
  else 6*v.t^2+6*v.l^2+2*hSq m v+3*(aSq m v+pSq m v)+24*v.r^2

theorem h_pos (m : Kind) (v : Dev) : 0 ≤ hSq m v :=
  add_nonneg (sq_nonneg _) (mul_nonneg (κ_pos m).le (sq_nonneg _))

theorem a_pos (m : Kind) (v : Dev) : 0 ≤ aSq m v :=
  add_nonneg (sq_nonneg _) (mul_nonneg (κ_pos m).le (sq_nonneg _))

theorem p_pos (m : Kind) (v : Dev) : 0 ≤ pSq m v :=
  add_nonneg (sq_nonneg _) (mul_nonneg (κ_pos m).le (sq_nonneg _))

theorem diag_le (m : Kind) (v : Dev) : diag m v ≤ N m v := by
  cases m <;> simp [N,diag,hSq,pSq,aSq,κ]
  · linarith only [sq_nonneg (2*v.f+3*v.q),sq_nonneg (2*v.g+v.p),
      sq_nonneg v.a,sq_nonneg v.b]
  · linarith only [sq_nonneg (2*v.f+3*v.b),sq_nonneg (2*v.g+v.a),
      sq_nonneg v.p,sq_nonneg v.q]
  · nlinarith [sq_nonneg v.f]

theorem coarse (m : Kind) (v : Dev) :
    4*v.t^2+6*v.l^2+2*hSq m v+3*(aSq m v+pSq m v)+24*v.r^2 ≤ N m v := by
  refine le_trans ?_ (diag_le m v)
  have ha := a_pos m v
  have hp := p_pos m v
  unfold diag
  split <;> linarith only [ha,hp,sq_nonneg v.t,sq_nonneg v.l,sq_nonneg v.r]

theorem N_pos (m : Kind) (v : Dev) : 0 ≤ N m v := by
  refine le_trans ?_ (coarse m v)
  have := a_pos m v
  have := h_pos m v
  have := p_pos m v
  positivity

def Small (m : Kind) (v : Dev) := N m v ≤ 1/100

theorem control {m : Kind} {v : Dev} (a : Small m v) :
    v.t^2 ≤ 1/400 ∧ hSq m v ≤ 1/200 ∧ aSq m v ≤ 1/300 ∧
      pSq m v ≤ 1/300 ∧ v.r^2 ≤ 1/2400 := by
  unfold Small at a
  have k := coarse m v
  have b := a_pos m v
  have c := h_pos m v
  have d := p_pos m v
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith only [a,b,c,d,k,sq_nonneg v.t,
    sq_nonneg v.l,sq_nonneg v.r]

end LJ.Rigid
end
