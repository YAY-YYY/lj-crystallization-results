import LJ.Q.Ledger
import LJ.Q.Arm

/-! Transfer from ordered interval indices to every geometric triangle. -/
noncomputable section
namespace LJ.Q
open Tri Tri.Data LJ.Edge
open LJ.Pack LJ.Stability

structure Approved (A : Data) (U : Budget) : Prop where
  order : 0 < A.grid.n
  basis : BasisOK A.m A.v
  matches_grid : A.QMatches
  boxes : Complete A.grid U
  positive : Positive U
  symm : ∀ a b c, U.side a b c = U.side a c b

variable {A : Data} {U : Budget} {a b c : ℝ}

theorem Approved.inside (h : Approved A U)
    (ha : A.grid.Active a) (hb : A.grid.Active b) (hc : A.grid.Active c)
    (ha' : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hu : c ≤ a+b) :
    A.qStar.C a b c + A.qStar.C a c b + A.qStar.C b c a ≤ cycle U a b c := by
  have hb' := ha'.trans_le hab
  have hc' := hb'.trans_le hbc
  have ht := tangent_sq (A.grid.band (A.grid.seek a)) (A.grid.band (A.grid.seek b))
    (radius_nonneg hc'.le) (radius_subadd hu)
  have hl := h.boxes.get (ha.mono hb hab) (hb.mono hc hbc) (hb.lt_size) hc.lt_size.le
  have hz : Actual A.grid (A.grid.seek a,A.grid.seek b,A.grid.seek c)
      (A.grid.param a,A.grid.param b,A.grid.param c) a b c :=
    ⟨ha.sq,hb.sq,by simpa only [third,if_neg hc.lt_size.ne] using hc.sq⟩
  have hh := hl.sound h.order h.positive valid_cube (unit_cube ha.pt hb.pt hc.pt) hz
  simp only [Supported,if_neg hc.lt_size.ne,Q.inner,Mesh.inside,Interior.cost,Inner.cut,Tensor.inside,
    ha.sq,hb.sq,hc.sq] at hh
  specialize hh ht
  rw [add_comm, ← sub_eq_add_neg,sub_nonneg] at hh
  rw [qScaled_corner h.matches_grid h.basis ha hb ha' hb' c,
    qScaled_corner h.matches_grid h.basis ha hc ha' hc' b,
    qScaled_corner h.matches_grid h.basis hb hc hb' hc' a] at hh
  have h1 : radius a ^ 2 * radius c ^ 2 * radius b ^ 2 =
      radius a ^ 2 * radius b ^ 2 * radius c ^ 2 := by ring
  have h2 : radius b ^ 2 * radius c ^ 2 * radius a ^ 2 =
      radius a ^ 2 * radius b ^ 2 * radius c ^ 2 := by ring
  rw [h1,h2,← mul_add,← mul_add] at hh
  have hpa := radius_pos ha'
  have hpb := radius_pos hb'
  have hpc := radius_pos hc'
  exact le_of_mul_le_mul_left hh (by positivity)

theorem Approved.outside (h : Approved A U)
    (ha : A.grid.Active a) (hb : A.grid.Active b) (hc : A.grid.node A.grid.size ≤ radius c)
    (ha' : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hu : c ≤ a+b) :
    A.qStar.C a b c ≤ cycle U a b c := by
  have hb' := ha'.trans_le hab
  have hc' := hb'.trans_le hbc
  let O := A.grid.outside (A.grid.seek a) (A.grid.seek b)
  have hd : 0 < O.D := Nat.mul_pos ha.sum_pos hb.sum_pos
  have hh := tangent_sq O.i O.j (radius_nonneg hc'.le) (radius_subadd hu)
  have hhp : (O.H:ℝ)^2 ≤ radius c ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  obtain ⟨w, hw, hcut, hz⟩ := O.exists_third (A.grid.param a) (A.grid.param b) hd hhp (by
    simp only [O,Mesh.outside,ha.sq,hb.sq] at *
    exact hh)
  have hl := h.boxes.get (ha.mono hb hab) hb.lt_size.le hb.lt_size le_rfl
  have hz' : Actual A.grid (A.grid.seek a,A.grid.seek b,A.grid.size)
      (A.grid.param a,A.grid.param b,w) a b c :=
    ⟨ha.sq,hb.sq,by simpa only [third,if_pos rfl] using hz⟩
  have hh' := hl.sound h.order h.positive valid_cube (unit_cube ha.pt hb.pt hw) hz'
  simp only [Supported,if_pos rfl] at hh'
  specialize hh' hd hcut
  change 0 ≤ (Q.outer A.grid (A.grid.seek a) (A.grid.seek b)).cost (A.grid.param a,A.grid.param b,w) + (2:ℝ)^(2*A.L) * (O.D:ℝ)^A.L *
      (Tensor.outside O (A.grid.param a,A.grid.param b,w))^A.m * cycle U a b c at hh'
  simp only [Exterior.cost,Q.outer,Tensor.outside] at hh'
  have hx : O.i.sq (A.grid.param a) = radius a ^ 2 := ha.sq
  have hy : O.j.sq (A.grid.param b) = radius b ^ 2 := hb.sq
  rw [hx,hy,hz] at hh'
  have hp : (0:ℝ) < O.D := Nat.cast_pos.mpr hd
  rw [neg_mul,add_comm, ← sub_eq_add_neg,sub_nonneg] at hh'
  change Q.numerator A.m (Q.table A.grid (A.grid.seek a) (A.grid.seek b)) _ _ _ _ * (O.D:ℝ)^A.L ≤ _ at hh'
  rw [qNum_cost h.matches_grid h.basis ha hb ha' hb' c] at hh'
  have hpa := radius_pos ha'
  have hpb := radius_pos hb'
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(2*A.L) *
    (radius a ^ 2 * radius b ^ 2)^A.m * O.D^A.L by positivity)
  linarith only [hh']

theorem Approved.ordered (h : Approved A U) (h0 : 0 < A.start) (h1 : A.start ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hu : c ≤ a+b) :
    A.qStar.C a b c + A.qStar.C a c b + A.qStar.C b c a ≤ cycle U a b c := by
  have ha' := h0.trans_le h1
  have ha0 : A.grid.node 0 ≤ radius a := by unfold start at h1; unfold radius; linarith
  have hb0 := ha0.trans (radius_mono hab)
  have hc0 := hb0.trans (radius_mono hbc)
  by_cases hb : A.grid.Active b
  · have ha : A.grid.Active a := ⟨ha0,(radius_mono hab).trans_lt hb.2⟩
    by_cases hc : A.grid.Active c
    · exact h.inside ha hb hc ha' hab hbc hu
    · have ho := le_of_not_gt (fun e => hc ⟨hc0,e⟩)
      rw [A.qStar.csymm a c,A.qStar.csymm b c,qCost_zero hc,qCost_zero hc,add_zero,add_zero]
      exact h.outside ha hb ho ha' hab hbc hu
  · have hc : ¬ A.grid.Active c :=
      fun e => hb ⟨hb0,(radius_mono hbc).trans_lt e.2⟩
    rw [A.qStar.csymm a b,A.qStar.csymm a c,qCost_zero hb,qCost_zero hc,qCost_zero hb]
    simpa using h.positive.cycle a b c

theorem Approved.cyclic (h : Approved A U) (h0 : 0 < A.start) :
    Cyclic (excess A.qStar U) A.start := by
  intro a b c ha hb hc ta tb tc
  unfold excess
  have s1 := h.symm a b c
  have s2 := h.symm b c a
  have s3 := h.symm c a b
  have ho (i j k : ℝ) (hi : A.start ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
      (hk : k ≤ i+j) := h.ordered h0 hi hij hjk hk
  unfold cycle at ho
  have e1 := A.qStar.csymm a b c
  have e2 := A.qStar.csymm a c b
  have e3 := A.qStar.csymm b c a
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · linarith [ho a b c ha hab hbc tc]
    rcases le_total a c with hac | hca
    · linarith [ho a c b ha hac hcb tb]
    · linarith [ho c a b hc hca hab (by linarith)]
  · rcases le_total a c with hac | hca
    · linarith [ho b a c hb hba hac (by linarith)]
    rcases le_total b c with hbc | hcb
    · linarith [ho b c a hb hbc hca ta]
    · linarith [ho c b a hc hcb hba (by linarith)]

end LJ.Q
end
