import LJ.Strain

/-! Weighted Cauchy bounds using the twelve-neighbour form. No shell multiplicity assumptions are used. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000

def dual (m : Kind) (s : Site) :=
  if m = .sq then
    (ρ m s-c m*layer s^2)^2/4 + (layer s^2)^2/8 + (ρ m s)^2/2 +
    4*(layer s^2+flag s^2)*ρ m s/8 + 4*flag s^2*layer s^2/32
  else
    (ρ m s-c m*layer s^2)^2/6 + (layer s^2)^2/6 + (ρ m s)^2/2 +
    4*(layer s^2+flag s^2)*ρ m s/3 + 4*flag s^2*layer s^2/24

theorem dual_le {m : Kind} {s : Site} (h : 2 ≤ R m s) :
    dual m s ≤ 4/3*R m s^2 := by
  have b : flag s^2 ≤ R m s/2 := by rw [flag_sq]; linarith [(flag_range s).2]
  have p := mul_le_mul_of_nonneg_right b (rho_pos m s)
  have q := mul_le_mul_of_nonneg_right b (sq_nonneg (layer s))
  have t := mul_nonneg (rho_pos m s) (sq_nonneg (layer s))
  by_cases hx : m = .sq <;>
    simp only [dual,R,c,hx,if_true,if_false] at p q t ⊢ <;>
      (first | linarith only [p,q,t,sq_nonneg (ρ m s),sq_nonneg (layer s^2)]
             | linarith only [p,q,t,sq_nonneg (ρ .sq s),sq_nonneg (layer s^2)])

theorem young (m : Kind) (v : Dev) (s : Site) (z : ℝ) :
    2*z*D m v s ≤ diag m v + z^2*dual m s := by
  by_cases hx : m = .sq <;>
    simp only [diag,dual,D,hSq,aSq,pSq,ρ,κ,hx,if_true,if_false]
  · linarith only [
      sq_nonneg (4*v.t-z*(x .sq s^2+1*y .sq s^2-c .sq*layer s^2)),
      sq_nonneg (8*v.l-z*(layer s^2)),
      sq_nonneg (2*v.f-z*(x .sq s^2-1*y .sq s^2)),
      sq_nonneg (2*v.g-z*(2*x .sq s*y .sq s)),
      sq_nonneg (8*v.a-z*(2*layer s*x .sq s)),
      sq_nonneg (8*v.b-z*(2*layer s*y .sq s)),
      sq_nonneg (8*v.p-z*(2*flag s*x .sq s)),
      sq_nonneg (8*v.q-z*(2*flag s*y .sq s)),
      sq_nonneg (32*v.r-z*(2*flag s*layer s))]
  · linarith only [
      sq_nonneg (6*v.t-z*(x m s^2+3*y m s^2-c m*layer s^2)),
      sq_nonneg (6*v.l-z*(layer s^2)),
      sq_nonneg (2*v.f-z*(x m s^2-3*y m s^2)),
      sq_nonneg (6*v.g-z*(6*x m s*y m s)),
      sq_nonneg (3*v.a-z*(2*layer s*x m s)),
      sq_nonneg (9*v.b-z*(6*layer s*y m s)),
      sq_nonneg (3*v.p-z*(2*flag s*x m s)),
      sq_nonneg (9*v.q-z*(6*flag s*y m s)),
      sq_nonneg (24*v.r-z*(2*flag s*layer s))]

theorem D_sq {m : Kind} {s : Site} (h : 2 ≤ R m s) (v : Dev) :
    D m v s^2 ≤ 4/3*N m v*R m s^2 := by
  let b := 4/3*R m s^2
  have p : 0 < b := by
    unfold b
    have t : 0 < R m s := by linarith
    positivity
  let z := D m v s/b
  have q : 2*z*D m v s ≤ N m v + z^2*b :=
    (young m v s z).trans (add_le_add (diag_le _ _)
      (mul_le_mul_of_nonneg_left (dual_le h) (sq_nonneg _)))
  have e : 2*z*D m v s-z^2*b = D m v s^2/b := by unfold z; field_simp; ring
  have e' := (div_le_iff₀ p).mp (show D m v s^2/b ≤ N m v by linarith only [q,e])
  exact e'.trans_eq (by unfold b; ring)

end LJ.Rigid
end
