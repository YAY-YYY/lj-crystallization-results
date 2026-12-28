import LJ.Double.Forms

/-! The actual physical scale starts at .763. Apply the .762 theorem
on the image of X separately for each term. -/
namespace LJ.Smaller
open LJ.Tri LJ.IP LJ.Stability LJ.Mix Finset
open LJ.Q (Approved due fees amount mass armFee boundValue topCost)
open LJ.Double (Across Global)

structure Sound (T : Term) (W : Axis) (U : Edge.Budget) : Prop where
  accepted : Approved T.A U
  cutoff : T.A.start = 0.762
  hS : 762^2*W.s^2 ≤ 763^2*T.S
  hH : 0 < T.H

def Eligible (W : Axis) (U : Edge.Budget) (ts : List Term) := ∀ T ∈ ts, Sound T W U

variable {W : Axis} {U : Edge.Budget} {T : Term}

theorem Sound.pos (h : Sound T W U) (hw : W.Ready) : 0 < T.S := by
  have hs : 0 < 762^2*W.s^2 := Nat.mul_pos (by decide) (pow_pos hw.pos _)
  have hh := hs.trans_le h.hS
  exact Nat.pos_of_ne_zero fun he => by simp [he] at hh

theorem Sound.q_pos (h : Sound T W U) (hw : W.Ready) : 0 < T.q W :=
  div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (h.pos hw))) (Nat.cast_pos.mpr hw.pos)

theorem Sound.scale (h : Sound T W U) (hw : W.Ready) :
    0.762 ≤ T.q W * 0.763 := by
  have hs : (0:ℝ) < W.s := Nat.cast_pos.mpr hw.pos
  have hh : (762:ℝ)^2*W.s^2 ≤ 763^2*T.S := by exact_mod_cast h.hS
  have he : 762*(W.s:ℝ) ≤ 763*Real.sqrt T.S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hh
  rw [Term.q,div_mul_eq_mul_div,le_div_iff₀ hs]
  linarith only [he]

theorem Sound.nonneg (h : Sound T W U) (hw : W.Ready) (hu : Across U)
    (X : Finset E) (hX : Sep 0.763 X) :
    0 ≤ pairs X (due T W U) + X.card * (amount T:ℝ) := by
  have hc : Global T.A.qStar U := by
    refine ⟨hu,?_⟩
    change Cyclic _ 0.762
    rw [← h.cutoff]
    exact h.accepted.cyclic (by rw [h.cutoff]; norm_num)
  let f : E → E := fun x => T.q W • x
  have hp := h.q_pos hw
  have hi : Function.Injective f := smul_right_injective E hp.ne'
  have eq (x y : E) : ‖f x - f y‖ = T.q W * ‖x-y‖ := by
    simp [f,← smul_sub,norm_smul,Real.norm_of_nonneg hp.le]
  have hs : Sep 0.762 (X.image f) := by
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [eq]
    exact (h.scale hw).trans (mul_le_mul_of_nonneg_left
      (hX _ ha _ hb (fun e => ne (congrArg f e))) hp.le)
  have hz := mul_nonneg (Int.cast_nonneg (R:=ℝ) |>.mpr h.hH.le) (hc.pairs_nonneg hs)
  rw [card_image_of_injective _ hi] at hz
  have h1 : pairs X (due T W U) = (T.H:ℝ) * pairs (X.image f) (Edge.fee T.A.qStar U) := by
    simp only [pairs,row,sum_image hi.injOn,hi.eq_iff,eq,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases e : x = y
    · simp [e]
    simp only [e,if_false,due,armFee,Edge.fee,mul_add]
  have h2 : (amount T:ℝ) = T.H * T.A.qStar.price := by
    rw [Data.qPrice_eq,amount,Int.cast_mul]
  rw [h1,h2]
  linarith only [hz]

end LJ.Smaller
