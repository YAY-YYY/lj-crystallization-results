import LJ.Edge.GainSupport

/-! Two observations with the same strict support, and the pair terms for
observations with different supports. -/
noncomputable section
namespace LJ.Edge.Gain

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

variable {X A B : Finset E} {v w : E}

theorem second_lower (hs : Sep d X) (v : E) :
    ((X.card:ℝ)-1)*D ≤ second X v := by
  have he := raw_sum hs v
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div,← mul_sum,
    sub_le_comm,le_div_iff₀ (pow_pos d_pos 2)] at he
  rw [D,second]
  linarith only [he]

theorem midpoint_sq (v w z : E) :
    ‖z-v‖^2+‖z-w‖^2 = 2*‖z-((2:ℝ)⁻¹ • (v+w))‖^2 + ‖v-w‖^2/2 := by
  have h1 : z-((2:ℝ)⁻¹ • (v+w)) = (2:ℝ)⁻¹ • ((z-v)+(z-w)) := by module
  have h2 : v-w = (z-w)-(z-v) := by abel
  rw [h1,h2,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    norm_add_sq_real,norm_sub_sq_real (z-w) (z-v),real_inner_comm (z-w) (z-v)]
  ring

theorem same (hs : Sep d X) (he : active X v = active X w) :
    (active X v).card * ‖v-w‖^2 ≤ 2*(D*deficit X v + D*deficit X w) := by
  let A := active X v
  let t := (2:ℝ)⁻¹ • (v+w)
  have hl := second_lower (Bond.sep_sub hs (active_sub X v)) t
  have hm : second A v + second A w = 2*second A t + A.card * (‖v-w‖^2/2) := by
    rw [second,second,second,← sum_add_distrib,mul_sum,← nsmul_eq_mul,← sum_const,
      ← sum_add_distrib]
    exact sum_congr rfl (fun z _ => midpoint_sq v w z)
  rw [deficit_eq,deficit_eq,← he]
  change (A.card:ℝ) * ‖v-w‖^2 ≤
    2*(second A v - ((A.card:ℝ)-1)*D + (second A w - ((A.card:ℝ)-1)*D))
  change ((A.card:ℝ)-1)*D ≤ second A t at hl
  linarith only [hl,hm]

def cross (A B : Finset E) : ℝ := ∑ y ∈ A, ∑ z ∈ B, ‖y-z‖^2

theorem cross_lower (hs : Sep d X) (ha : A ⊆ X) (hb : B ⊆ X) :
    2*D*((A.card:ℝ)*B.card - (A∩B).card) ≤ cross A B := by
  have hl : (∑ y ∈ A, ∑ z ∈ B, (d^2 - if y = z then d^2 else 0)) ≤ cross A B := by
    refine sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
    split
    next he => rw [he,sub_self];exact sq_nonneg _
    next he => rw [sub_zero]; exact pow_le_pow_left₀ d_pos.le (hs y (ha hy) z (hb hz) he) 2
  simp only [sum_sub_distrib,sum_ite_eq,← sum_filter,filter_mem_eq_inter,
    sum_const,nsmul_eq_mul] at hl
  rw [D]
  linarith only [hl]

theorem cross_expand (A B : Finset E) (v w : E) :
    cross A B = B.card * second A v + A.card * second B w -
      2*⟪moment A v,moment B w⟫ + (A.card:ℝ)*B.card * ‖v-w‖^2 +
      2*⟪(B.card:ℝ) • moment A v - (A.card:ℝ) • moment B w,v-w⟫ := by
  have he (y z : E) : ‖y-z‖^2 = ‖y-v‖^2 + ‖z-w‖^2 - 2*⟪y-v,z-w⟫ +
      ‖v-w‖^2 + 2*(⟪y-v,v-w⟫-⟪z-w,v-w⟫) := by
    rw [show y-z = (y-v)-(z-w)+(v-w) by abel,norm_add_sq_real,norm_sub_sq_real,
      inner_sub_left (y-v) (z-w) (v-w)]
    ring
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  unfold cross second moment
  conv_lhs => arg 2; ext y; arg 2; ext z; rw [he]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← inner_sum,← sum_inner]
  ring

def sepCount (k j : ℕ) := if k = j then 2 else k-j+(j-k)

theorem sepCount_le (h : A ≠ B) :
    (sepCount A.card B.card:ℝ) ≤ (A.card:ℝ) + B.card - 2*(A∩B).card := by
  have ha : A∩B ⊆ A := inter_subset_left
  have hb : A∩B ⊆ B := inter_subset_right
  have ha' := card_le_card ha
  have hb' := card_le_card hb
  have hk : sepCount A.card B.card + 2*(A∩B).card ≤ A.card+B.card := by
    have hne : ¬ (A.card ≤ (A∩B).card ∧ B.card ≤ (A∩B).card) :=
      fun t => h ((eq_of_subset_of_card_le ha t.1).symm.trans (eq_of_subset_of_card_le hb t.2))
    unfold sepCount
    split <;> omega
  rw [le_sub_iff_add_le]
  exact_mod_cast hk

end LJ.Edge.Gain
end
