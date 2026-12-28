import LJ.Price9.Radial
import LJ.Price9.Prices
import LJ.Price8.Accounts
import LJ.Smaller.Combine

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem valid0 (h : Q.Approved C7.ang (Double.budget C7.offers)) :
    Smaller.Sound term0 axis (Double.budget C7.offers) where
  accepted := h.replaceRef ref0
  cutoff := by
    change (↑(762:ℕ):ℝ)/1000 = 0.762
    norm_num
  hS := by decide +kernel
  hH := by decide +kernel

theorem valid1 (h : Q.Approved C7.ang (Double.budget C7.offers)) :
    Smaller.Sound term1 axis (Double.budget C7.offers) where
  accepted := h.replaceRef ref1
  cutoff := by
    change (↑(762:ℕ):ℝ)/1000 = 0.762
    norm_num
  hS := by decide +kernel
  hH := by decide +kernel

theorem valid2 (h : Q.Approved C7.ang (Double.budget C7.offers)) :
    Smaller.Sound term2 axis (Double.budget C7.offers) where
  accepted := h.replaceRef ref2
  cutoff := by
    change (↑(762:ℕ):ℝ)/1000 = 0.762
    norm_num
  hS := by decide +kernel
  hH := by decide +kernel

theorem valid3 (h : Q.Approved C7.ang (Double.budget C7.offers)) :
    Smaller.Sound term3 axis (Double.budget C7.offers) where
  accepted := h.replaceRef ref3
  cutoff := by
    change (↑(762:ℕ):ℝ)/1000 = 0.762
    norm_num
  hS := by decide +kernel
  hH := by decide +kernel

theorem all_valid (h : Q.Approved C7.ang (Double.budget C7.offers)) :
    Smaller.Eligible axis (Double.budget C7.offers) (terms atoms) :=
  List.forall_mem_cons.mpr ⟨valid0 h,
  List.forall_mem_cons.mpr ⟨valid1 h,
  List.forall_mem_cons.mpr ⟨valid2 h,
  List.forall_mem_cons.mpr ⟨valid3 h,
    by simp⟩⟩⟩⟩

theorem assemble (h : Q.Approved C7.ang (Double.budget C7.offers)) :
    Smaller.Witness axis (Double.budget C7.offers) (terms atoms) where
  ready := normalized
  valid := all_valid h
  budget := Price8.budget_ok
  spec := spectral
  fits := radial (all_valid h)
  floor := floor_bound

end LJ.Price9
