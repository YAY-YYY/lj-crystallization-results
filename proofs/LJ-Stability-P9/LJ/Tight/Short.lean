import LJ.SepForce

/-! Choose a shortest bond, oriented from the endpoint nearer to the trap centre. -/
noncomputable section
namespace LJ.Stability.Bond.Refined
open Finset Filter
open scoped Classical RealInnerProductSpace


def d : ℝ := 0.763

theorem d_pos : 0 < d := by norm_num [d]
theorem d_lt : d < 1 := by norm_num [d]

theorem shortest {X : Finset E} (h : ¬Sep d X) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ‖x‖ ≤ ‖y‖ ∧ ‖y-x‖ < d ∧ Sep ‖y-x‖ X := by
  unfold Sep at h
  push_neg at h
  obtain ⟨a,ha,b,hb,hab,hab'⟩ := h
  have H : (a,b) ∈ X.offDiag := mem_offDiag.mpr ⟨ha,hb,hab⟩
  obtain ⟨⟨u,v⟩,huv,hmin⟩ :=
    X.offDiag.exists_min_image (fun p => ‖p.1 - p.2‖) ⟨_,H⟩
  obtain ⟨hu,hv,he⟩ := mem_offDiag.mp huv
  have hm : ‖u-v‖ < d := (hmin _ H).trans_lt hab'
  have hs : Sep ‖u-v‖ X :=
    fun x hx y hy E => hmin (x,y) (mem_offDiag.mpr ⟨hx,hy,E⟩)
  rcases le_total ‖u‖ ‖v‖ with h|h
  · rw [norm_sub_rev u v] at hm hs
    exact ⟨u,hu,v,hv,he,h,hm,hs⟩
  · exact ⟨v,hv,u,hu,he.symm,h,hm,hs⟩

def dir (z : E) : E := ‖z‖⁻¹ • z

theorem dir_unit {z : E} (h : 0 < ‖z‖) : ‖dir z‖ = 1 := by
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

theorem dir_smul {z : E} (h : 0 < ‖z‖) : ‖z‖ • dir z = z := by
  rw [dir,smul_inv_smul₀ h.ne']

theorem toward {x y : E} (hne : x ≠ y) (h : ‖x‖ ≤ ‖y‖) :
    -‖y-x‖ ≤ 2*⟪x,dir (y-x)⟫ := by
  have hp := norm_sub_pos_iff.mpr hne.symm
  apply (mul_le_mul_iff_of_pos_left hp).mp
  rw [dir,inner_smul_right,mul_left_comm ‖y-x‖,mul_inv_cancel_left₀ hp.ne']
  have he := norm_add_sq_real x (y-x)
  rw [add_sub_cancel] at he
  nlinarith [pow_le_pow_left₀ (norm_nonneg x) h 2]

structure Short (b : ℝ) where
  X : Finset E
  x : E
  y : E
  hx : x ∈ X
  hy : y ∈ X
  hp : 0 < ‖y-x‖
  hd : ‖y-x‖ < d
  hs : Sep ‖y-x‖ X
  hr : (∑ z ∈ X.erase x, V ‖z-x‖) < -b
  hf : -(1/10) ≤ ∑ z ∈ X.erase x, pull (z-x) (dir (y-x))

theorem short_exists {b : ℝ} (hb : 0 < b)
    (h : ∀ X : Finset E, Sep d X → -(X.card:ℝ)*b ≤ energy X)
    (bad : ∃ Z : Finset E, energy Z < -(Z.card:ℝ)*b) : Nonempty (Short b) := by
  have ex : ∃ m : ℕ, ∃ Z : Finset E, Z.card = m ∧ energy Z < -(Z.card:ℝ)*b := by
    obtain ⟨Z,hz⟩ := bad
    exact ⟨_,Z,rfl,hz⟩
  obtain ⟨Z,hZ,hZ'⟩ := Nat.find_spec ex
  obtain ⟨ε,he,heb,heZ⟩ := small_trap hZ'
  have hz : trap ε Z < 0 := heZ.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) hb.le)
  obtain ⟨X,hX,hm⟩ := exists_min_trap he Z hz
  have heX := ((energy_le_trap he.le X).trans (hm Z rfl)).trans_lt heZ
  rw [← hX] at heX
  obtain ⟨x,hx,y,hy,hne,hxy,hd,hs⟩ :=
    shortest (X:=X) (fun he => (not_le_of_gt heX) (h X he))
  have hr : -((X.erase x).card:ℝ)*b ≤ energy (X.erase x) := by
    by_contra! hh
    have hu := Nat.find_min' ex ⟨X.erase x,rfl,hh⟩
    rw [← hZ,← hX] at hu
    exact (not_le_of_gt (card_erase_lt_of_mem hx)) hu
  refine ⟨⟨X,x,y,hx,hy,norm_sub_pos_iff.mpr hne.symm,hd,hs,?_,?_⟩⟩
  · rw [erase_energy hx] at heX
    conv_lhs => arg 2; ext z; rw [norm_sub_rev z x]
    have hh : ((X.erase x).card:ℝ) + 1 = X.card := by exact_mod_cast card_erase_add_one hx
    rw [← hh] at heX
    linarith
  · rw [← hX] at hm
    rw [force hm hx]
    have hlow : -1 ≤ 2*⟪x,dir (y-x)⟫ :=
      (neg_le_neg (hd.le.trans d_lt.le)).trans (toward hne hxy)
    linarith [mul_le_mul_of_nonneg_left hlow he.le]

end LJ.Stability.Bond.Refined
end
