import LJ.Binomial
import LJ.Sphere

/-! A unit vector on the 2-sphere as a rank-one complex projector. -/
noncomputable section
namespace LJ.Spin
open Complex Finset Angular
open scoped RealInnerProductSpace ComplexConjugate

structure Lift (x : Dir) where
  a : ℂ
  b : ℂ
  aa : a * conj a = (1 + (x.val 2 : ℂ))/2
  bb : b * conj b = (1 - (x.val 2 : ℂ))/2
  ab : a * conj b = ((x.val 0 : ℂ) + (x.val 1 : ℂ)*I)/2

def lift (x : Dir) : Lift x := by
  have hz := abs_le.mp (unit_le x 2)
  have h := unit_sum x
  by_cases e : 1 + x.val 2 = 0
  · have hz' : x.val 2 = -1 := by linarith
    have h0 : x.val 0 = 0 := by nlinarith [sq_nonneg (x.val 1)]
    have h1 : x.val 1 = 0 := by nlinarith
    exact ⟨0,1,by simp [hz'],by norm_num [hz'],by simp [h0,h1]⟩
  let t := Real.sqrt ((1 + x.val 2)/2)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne (show 0 ≤ 1+x.val 2 by linarith) (Ne.symm e)])
  have ht2 : (t:ℂ)^2 = (1 + (x.val 2 : ℂ))/2 := by
    simpa [t] using congrArg Complex.ofReal (Real.sq_sqrt (show 0 ≤ (1 + x.val 2)/2 by linarith))
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  refine ⟨t,((x.val 0 : ℂ) - (x.val 1 : ℂ)*I)/(2*t),?_,?_,?_⟩
  · rw [conj_ofReal,← sq,ht2]
  · simp only [map_div₀,map_mul,map_sub,conj_ofReal,conj_I,conj_ofNat]
    have hs : (x.val 0:ℂ)^2 + (x.val 1:ℂ)^2 + (x.val 2:ℂ)^2 = 1 := by simpa using congrArg Complex.ofReal h
    field_simp
    linear_combination 2*hs + 4*((x.val 2:ℂ)-1) * ht2 - 2*(x.val 1:ℂ)^2 * I_sq
  · simp only [map_div₀,map_mul,map_sub,conj_ofReal,conj_I,conj_ofNat]
    field_simp
    ring

variable {x y : Dir} (u : Lift x) (v : Lift y)
theorem ba : u.b * conj u.a = ((x.val 0 : ℂ) - (x.val 1 : ℂ)*I)/2 := by
  have h := congrArg (conj : ℂ → ℂ) u.ab
  simp only [map_mul,starRingEnd_self_apply,map_div₀,map_add,conj_ofReal,conj_I,conj_ofNat] at h
  rw [mul_comm,h]
  ring

theorem one (u : Lift x) : u.a * conj u.a + u.b * conj u.b = 1 := by
  rw [u.aa,u.bb]; ring

theorem inner3 (a b : E) : ⟪a,b⟫ = a 0*b 0 + a 1*b 1 + a 2*b 2 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,conj_trivial,mul_comm]

theorem plus :
    ((-conj u.b)*(-v.b) + (conj u.a)*v.a)*(u.a*conj v.a+u.b*conj v.b) =
      (((⟪x.val,y.val⟫ : ℝ):ℂ)+1)/2 := by
  have h :
      ((-conj u.b)*(-v.b) + (conj u.a)*v.a)*(u.a*conj v.a+u.b*conj v.b) =
      (u.a*conj u.a)*(v.a*conj v.a)+(u.b*conj u.b)*(v.b*conj v.b)+
      (u.a*conj u.b)*(v.b*conj v.a)+(u.b*conj u.a)*(v.a*conj v.b) := by ring
  rw [h,u.aa,u.bb,v.aa,v.bb,u.ab,v.ab,ba u,ba v,inner3]
  push_cast
  linear_combination -((x.val 1 : ℂ)*y.val 1 / 2) * I_sq

theorem minus :
    ((-conj u.b)*conj v.a + conj u.a*conj v.b)*(u.a*(-v.b)+u.b*v.a) =
      (((⟪x.val,y.val⟫ : ℝ):ℂ)-1)/2 := by
  linear_combination plus u v - (v.a * conj v.a + v.b * conj v.b) * one u - one v

end LJ.Spin
end

