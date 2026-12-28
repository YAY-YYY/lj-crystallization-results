import LJ.Round
import LJ.MatAB
import LJ.MatABC
import LJ.MatSquare

/-! Positive definiteness by explicit sums of squares over ℚ. The last coordinate is a squared displacement. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


namespace Code

theorem score_bound {m : Kind} {v : Dev} (h : Controlled m v) :
    score m v (full m) ≤ A*((1195/100:ℝ)-48*(1446/100))*N m v := by
  have e := h.energy
  have u := h.us
  cases m
  · rw [full_aba]
    simp [score,N,pSq,hSq,aSq,Rigid.κ] at e ⊢
    norm_num [A,G,value,dot,Ten.map,applyRow,total_aba]
    linarith only [e,u,
      sq_nonneg (v.t-v.l),sq_nonneg (v.t-v.u),sq_nonneg (v.l+v.u),
      sq_nonneg (2*v.f+3*v.q),sq_nonneg (2*v.g+v.p),
      sq_nonneg v.t,sq_nonneg v.l,sq_nonneg v.f,sq_nonneg v.g,sq_nonneg v.a,
      sq_nonneg v.b,sq_nonneg v.p,sq_nonneg v.q,sq_nonneg v.r,sq_nonneg v.u]
  · rw [full_abc]
    simp [score,N,pSq,hSq,aSq,Rigid.κ] at e ⊢
    norm_num [A,G,value,dot,Ten.map,applyRow,total_abc]
    linarith only [e,u,
      sq_nonneg (v.t-v.l),sq_nonneg (v.t-v.u),sq_nonneg (v.l+v.u),
      sq_nonneg (2*v.f+3*v.b),sq_nonneg (2*v.g+v.a),
      sq_nonneg v.t,sq_nonneg v.l,sq_nonneg v.f,sq_nonneg v.g,sq_nonneg v.a,
      sq_nonneg v.b,sq_nonneg v.p,sq_nonneg v.q,sq_nonneg v.r,sq_nonneg v.u]
  · rw [full_sq]
    simp [score,N,pSq,hSq,aSq,Rigid.κ] at e ⊢
    norm_num [A,G,value,dot,Ten.map,applyRow,total_sq]
    linarith only [e,u,
      sq_nonneg (2*v.t+3*v.l),sq_nonneg (v.t-3*v.u),sq_nonneg (v.l+2*v.u),
      sq_nonneg v.t,sq_nonneg v.l,sq_nonneg v.f,sq_nonneg v.g,sq_nonneg v.a,
      sq_nonneg v.b,sq_nonneg v.p,sq_nonneg v.q,sq_nonneg v.r,sq_nonneg v.u]

end Code

end LJ.Rigid
end
