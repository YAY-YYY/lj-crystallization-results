import LJ.Curve

/-! Kernel integer tangents round downward, and the endpoint test is sufficient. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

def bond (μ : ℕ) (x : ℝ) := (H:ℝ)*J μ (x/G)
def boundT (μ t : ℕ) (x : ℝ) := (H:ℝ)*tangent μ ((t:ℝ)/G) (x/G)

theorem tanVal_le (μ t x : ℕ) (ht : 0 < t) : (tanVal μ t x:ℝ) ≤ boundT μ t x := by
  unfold tanVal
  dsimp only
  rw [Int.cast_sub]
  refine le_trans (sub_le_sub (div_le _ _ ?_) le_rfl) (le_of_eq ?_)
  · push_cast; positivity
  · unfold boundT tangent J J' V
    norm_num [H,S,G]
    have h : 0 < (t:ℝ) := by positivity
    field_simp
    ring

theorem tan_refl (μ x : ℕ) (h : 0 < x) : (tanVal μ x x:ℝ) ≤ bond μ x := by
  simpa [bond,boundT,tangent] using tanVal_le μ x x h

theorem curved_iff (μ t : ℕ) : curved μ t = true ↔ 0 ≤ K μ ((t:ℝ)/G) := by
  unfold curved K
  rw [decide_eq_true_eq]
  have e : 2*μ*t^8+24*t^3*G^5 ≤ 42*G^8 ↔
      2*(μ:ℝ)*t^8+24*t^3*(G:ℝ)^5 ≤ 42*(G:ℝ)^8 := by norm_cast
  rw [e]
  norm_num [G]
  constructor <;> intro h <;> linarith

theorem line_iff (b p x y : ℝ) :
    b ≤ (H:ℝ)*y+p*x ↔ b/H+(-p*G/H)*(x/G) ≤ y := by
  have g := gp
  have hh := hp
  rw [show b/H+(-p*G/H)*(x/G) = (b-p*x)/H by field_simp [hp.ne']; ring]
  rw [div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem lower_le {l r : ℕ} {x : ℝ} (i : Within l r x) (hl : 0 < l) (μ t : ℕ) (p : ℤ) :
    (lower μ l r t p:ℝ) ≤ bond μ x+(p:ℝ)*x := by
  have lr : (l:ℝ) ≤ r := i.1.trans i.2
  have hr : 0 < r := by exact_mod_cast (show 0 < (r:ℝ) from
    lt_of_lt_of_le (by exact_mod_cast hl) lr)
  have a := div_le_div_of_nonneg_right i.1 gp.le
  have b := div_le_div_of_nonneg_right i.2 gp.le
  have h0 : 0 < (l:ℝ)/G := div_pos (by positivity) gp
  have hm : 0 ≤ (μ:ℝ) := by positivity
  have right := add_le_add (tan_refl μ r hr) (le_refl ((p:ℝ)*r))
  unfold lower
  dsimp only
  split
  next e =>
    let z := if t > 0 ∧ curved μ t then t else l
    have hz : 0 < z ∧ curved μ z := by
      unfold z
      split
      · assumption
      · exact ⟨hl,e⟩
    have h1 := add_le_add (tanVal_le μ z l hz.1) (le_refl ((p:ℝ)*l))
    have h2 := add_le_add (tanVal_le μ z r hz.1) (le_refl ((p:ℝ)*r))
    push_cast
    rw [bond,line_iff]
    refine supports hm h0 (div_pos (by exact_mod_cast hz.1) gp)
      ((curved_iff _ _).mp e) ((curved_iff _ _).mp hz.2) ?_ ?_ ?_ a b
    · rw [← line_iff]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans h1)
    · rw [← line_iff]
      exact (min_le_left _ _).trans ((min_le_right _ _).trans h2)
    · rw [← line_iff]
      exact (min_le_right _ _).trans right
  next e =>
    have h1 := add_le_add (tan_refl μ l hl) (le_refl ((p:ℝ)*l))
    push_cast
    rw [bond,line_iff]
    refine chord_below hm h0 (le_of_not_ge (mt (curved_iff μ l).mpr e)) ?_ ?_ a b
    · rw [← line_iff]
      exact (min_le_left _ _).trans h1
    · rw [← line_iff]
      exact (min_le_right _ _).trans right

end LJ.Screen
end
