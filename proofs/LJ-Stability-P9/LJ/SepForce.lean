import LJ.SepTrap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Force balance at a trapped minimizer, established by moving one particle. -/
noncomputable section
namespace LJ.Stability.Bond
open Finset Filter
open scoped Classical RealInnerProductSpace

open scoped Topology

def pull (z n : E) := 12*⟪z,n⟫ * (1/‖z‖^8 - 1/‖z‖^14)

theorem line_deriv (x n : E) : HasDerivAt (fun t : ℝ => x + t • n) n 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const n).const_add x

theorem line_V {x y : E} (h : x ≠ y) (n : E) :
    HasDerivAt (fun t : ℝ => V ‖x + t • n - y‖) (-pull (y-x) n) 0 := by
  have hp := norm_sub_pos_iff.mpr h
  have hs := ((line_deriv x n).sub_const y).norm_sq
  simp only [zero_smul,add_zero] at hs
  have h1 := (hasDerivAt_const (0:ℝ) (1:ℝ)).div (hs.pow 6)
    (by simp only [zero_smul,add_zero]; positivity)
  have h2 := (hasDerivAt_const (0:ℝ) (2:ℝ)).div (hs.pow 3)
    (by simp only [zero_smul,add_zero]; positivity)
  have hm := h1.sub h2
  simp only [← pow_mul,zero_smul,add_zero] at hm
  change HasDerivAt (fun t : ℝ => 1/‖x+t•n-y‖^(2*6) - 2/‖x+t•n-y‖^(2*3)) _ _
  convert hm using 1
  rw [pull, ← neg_sub x y, norm_neg, inner_neg_left]
  norm_num
  field_simp
  ring

theorem erase_energy {X : Finset E} {x : E} (hx : x ∈ X) :
    energy X = energy (X.erase x) + ∑ y ∈ X.erase x, V ‖x-y‖ := by
  have er : row X V x = ∑ y ∈ X.erase x, V ‖x-y‖ := by
    rw [row,← sum_erase_add X _ hx,if_pos rfl,add_zero]
    exact sum_congr rfl fun y hy => if_neg (mem_erase.mp hy).1.symm
  rw [energy,energy,pairs_erase _ hx,er]
  ring

def site (ε : ℝ) (X : Finset E) (x : E) : ℝ := (∑ y ∈ X, V ‖x-y‖) + ε*‖x‖^2

theorem insert_trap (ε : ℝ) {X : Finset E} {x : E} (hx : x ∉ X) :
    trap ε (insert x X) = trap ε X + site ε X x := by
  rw [trap,trap,site,erase_energy (mem_insert_self _ _),erase_insert hx,sum_insert hx]
  ring

theorem min_site {X : Finset E} {ε : ℝ} (hm : ∀ Y : Finset E, Y.card = X.card → trap ε X ≤ trap ε Y)
    {x : E} (hx : x ∈ X) (n : E) :
    IsLocalMin (fun t : ℝ => site ε (X.erase x) (x + t • n)) 0 := by
  have h0 : x ∈ (↑(X.erase x) : Set E)ᶜ := not_mem_erase _ _
  have hc : Tendsto (fun t : ℝ => x + t • n) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x n).continuousAt.tendsto
  have ht : ∀ᶠ t : ℝ in 𝓝 0, x+t•n ∉ X.erase x :=
    hc.eventually ((X.erase x).isClosed.isOpen_compl.eventually_mem h0)
  filter_upwards [ht] with t h
  have g := hm (insert (x+t•n) (X.erase x)) (by rw [card_insert_of_not_mem h,card_erase_add_one hx])
  have e := insert_trap ε (not_mem_erase x X)
  rw [insert_erase hx] at e
  rw [e,insert_trap ε h] at g
  simpa only [zero_smul,add_zero] using (le_of_add_le_add_left g)

theorem force {X : Finset E} {ε : ℝ} (hm : ∀ Y : Finset E, Y.card = X.card → trap ε X ≤ trap ε Y)
    {x : E} (hx : x ∈ X) (n : E) :
    ∑ y ∈ X.erase x, pull (y-x) n = ε*(2*⟪x,n⟫) := by
  have hs := HasDerivAt.sum (u:= X.erase x)
    (A:=fun y (t:ℝ) => V ‖x+t•n-y‖) (A':=fun y => -pull (y-x) n)
    (fun y hy => line_V (mem_erase.mp hy).1.symm n)
  have hp := ((line_deriv x n).norm_sq).const_mul ε
  have he := (min_site hm hx n).hasDerivAt_eq_zero (hs.add hp)
  rw [sum_neg_distrib,zero_smul,add_zero] at he
  linarith

end LJ.Stability.Bond
end
