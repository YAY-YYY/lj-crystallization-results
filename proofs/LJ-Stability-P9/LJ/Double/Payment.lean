import LJ.Edge.Gain

/-! Two observers on a circle. An unordered pair is charged in a small
ball about its midpoint, with a smaller charge on the surrounding shell. -/
noncomputable section
namespace LJ.Double
open Finset LJ.Stability LJ.Edge LJ.Edge.Gain
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

def mid (x y : E) := (2:ℝ)⁻¹ • (x+y)
def hit (v m : E) (h : ℝ) : ℝ := if ‖v-m‖ ≤ h then 1 else 0

def near (t : ℝ) := max 0 (1.18 - t^2/d^2)
def far (t : ℝ) := 2/3 * max 0 (1.09 - t^2/d^2)
def extra (t : ℝ) := near t - far t

def item (v x y : E) :=
  if x = y then (0:ℝ) else
    (extra ‖x-y‖*hit v (mid x y) 0.162 + far ‖x-y‖*hit v (mid x y) 0.381)/2

def paid (X : Finset E) (v : E) := ∑ x ∈ X, ∑ y ∈ X, item v x y

theorem far_nn (t : ℝ) : 0 ≤ far t :=
  mul_nonneg (by norm_num) (le_max_left _ _)

theorem extra_nn (t : ℝ) : 0 ≤ extra t := by
  have h : max 0 (1.09-t^2/d^2) ≤ near t :=
    max_le_max le_rfl (by linarith)
  unfold extra far
  linarith [le_max_left 0 (1.09-t^2/d^2)]

theorem hit_nn (v m : E) (h : ℝ) : 0 ≤ hit v m h := by
  unfold hit; split <;> norm_num

theorem item_nn (v x y : E) : 0 ≤ item v x y := by
  unfold item
  split
  · exact le_rfl
  exact div_nonneg (add_nonneg (mul_nonneg (extra_nn _) (hit_nn _ _ _))
    (mul_nonneg (far_nn _) (hit_nn _ _ _))) (by norm_num)

theorem paid_nn (X : Finset E) (v : E) : 0 ≤ paid X v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => item_nn _ _ _

theorem paid_mono {X Y : Finset E} (h : Y ⊆ X) (v : E) : paid Y v ≤ paid X v := by
  refine le_trans (sum_le_sum (s:=Y) (fun x _ => sum_le_sum_of_subset_of_nonneg
    (f:=item v x) h (fun _ _ _ => item_nn _ _ _))) ?_
  exact sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => sum_nonneg (fun _ _ => item_nn _ _ _))

theorem item_symm (v x y : E) : item v x y = item v y x := by
  rw [item,item,norm_sub_rev y x,show mid y x = mid x y by simp [mid,add_comm]]
  by_cases h : x = y
  · simp [h]
  · simp [h,Ne.symm h]

variable {X : Finset E} {x y v : E}

theorem active_mid (hs : Sep d X) (hx : x ∈ active X v)
    (hy : y ∈ active X v) (hne : x ≠ y) : ‖v-mid x y‖ ≤ 0.381 := by
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hy,hb⟩ := mem_filter.mp hy
  have ht := pow_le_pow_left₀ d_pos.le (hs x hx y hy hne) 2
  have hm := midpoint_sq x y v
  rw [norm_sub_rev v x,norm_sub_rev v y] at hm
  unfold D d at ha hb
  unfold d at ht
  apply le_of_sq_le_sq _ (by norm_num)
  unfold mid
  linarith only [ht,ha,hb,hm]

end LJ.Double
end
