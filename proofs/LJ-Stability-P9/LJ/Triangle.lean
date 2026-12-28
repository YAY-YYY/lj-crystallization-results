import LJ.Tangent

/-! Transfer from ordered interval indices to every geometric triangle. -/
noncomputable section
namespace LJ.Tri.Data
open LJ.Pack LJ.Stability

structure Certified (A : Data) : Prop where
  basis : BasisOK A.m A.v
  matches_grid : A.Matches
  boxes : A.grid.All

variable {A : Data} {a b c : ℝ}

theorem Certified.inside (h : A.Certified)
    (ha : A.grid.Active a) (hb : A.grid.Active b) (hc : A.grid.Active c)
    (ha' : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hu : c ≤ a+b) :
    A.star.C a b c + A.star.C a c b + A.star.C b c a ≤ 0 := by
  have hb' := ha'.trans_le hab
  have hc' := hb'.trans_le hbc
  have ht := tangent_sq (A.grid.band (A.grid.seek a)) (A.grid.band (A.grid.seek b))
    (radius_nonneg hc'.le) (radius_subadd hu)
  have hh := Mesh.inside_ok h.boxes (ha.mono hb hab) (hb.mono hc hbc) hc.lt_size _
    (unit_cube ha.pt hb.pt hc.pt) (by simpa only [Mesh.inside,Inner.cut,ha.sq,hb.sq,hc.sq] using ht)
  simp only [Mesh.inside,Inner.cost,ha.sq,hb.sq,hc.sq,neg_nonneg] at hh
  rw [scaled_corner h.matches_grid h.basis ha hb ha' hb' c,
    scaled_corner h.matches_grid h.basis ha hc ha' hc' b,
    scaled_corner h.matches_grid h.basis hb hc hb' hc' a] at hh
  have h1 : radius a ^ 2 * radius c ^ 2 * radius b ^ 2 =
      radius a ^ 2 * radius b ^ 2 * radius c ^ 2 := by ring
  have h2 : radius b ^ 2 * radius c ^ 2 * radius a ^ 2 =
      radius a ^ 2 * radius b ^ 2 * radius c ^ 2 := by ring
  rw [h1,h2,← mul_add,← mul_add] at hh
  have hpa := radius_pos ha'
  have hpb := radius_pos hb'
  have hpc := radius_pos hc'
  exact nonpos_of_mul_nonpos_right hh (by positivity)

theorem Certified.outside (h : A.Certified)
    (ha : A.grid.Active a) (hb : A.grid.Active b) (hc : A.grid.node A.grid.size ≤ radius c)
    (ha' : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hu : c ≤ a+b) :
    A.star.C a b c ≤ 0 := by
  have hb' := ha'.trans_le hab
  have hc' := hb'.trans_le hbc
  let O := A.grid.outside (A.grid.seek a) (A.grid.seek b)
  have hd : 0 < O.D := Nat.mul_pos ha.sum_pos hb.sum_pos
  have hh := tangent_sq O.i O.j (radius_nonneg hc'.le) (radius_subadd hu)
  have hhp : (O.H:ℝ)^2 ≤ radius c ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  obtain ⟨w, hw, hcut, hz⟩ := O.exists_third (A.grid.param a) (A.grid.param b) hd hhp (by
    simp only [O,Mesh.outside,ha.sq,hb.sq] at *
    exact hh)
  have hh' := Mesh.outside_ok h.boxes (ha.mono hb hab) hb.lt_size hd _
    (unit_cube ha.pt hb.pt hw) hcut
  change 0 ≤ O.cost (A.grid.param a,A.grid.param b,w) at hh'
  simp only [Outer.cost,hz] at hh'
  have hx : O.i.sq (A.grid.param a) = radius a ^ 2 := ha.sq
  have hy : O.j.sq (A.grid.param b) = radius b ^ 2 := hb.sq
  rw [hx,hy] at hh'
  have hp : (0:ℝ) < O.D := Nat.cast_pos.mpr hd
  have hg := neg_nonneg.mp (nonneg_of_mul_nonneg_left hh' (by positivity))
  change num A.m (A.grid.table (A.grid.seek a) (A.grid.seek b)) _ _ _ _ ≤ 0 at hg
  rw [num_cost h.matches_grid h.basis ha hb ha' hb' c] at hg
  have hpa := radius_pos ha'
  have hpb := radius_pos hb'
  exact nonpos_of_mul_nonpos_right hg (by positivity)

def start (A : Data) : ℝ := (A.grid.node 0:ℝ) / 1000

theorem Certified.ordered (h : A.Certified) (h0 : 0 < A.start) (h1 : A.start ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hu : c ≤ a+b) :
    A.star.C a b c + A.star.C a c b + A.star.C b c a ≤ 0 := by
  have ha' := h0.trans_le h1
  have ha0 : A.grid.node 0 ≤ radius a := by unfold start at h1; unfold radius; linarith
  have hb0 := ha0.trans (radius_mono hab)
  have hc0 := hb0.trans (radius_mono hbc)
  by_cases hb : A.grid.Active b
  · have ha : A.grid.Active a := ⟨ha0,(radius_mono hab).trans_lt hb.2⟩
    by_cases hc : A.grid.Active c
    · exact h.inside ha hb hc ha' hab hbc hu
    · have ho := le_of_not_gt (fun e => hc ⟨hc0,e⟩)
      rw [A.star.csymm a c,A.star.csymm b c,cost_zero hc,cost_zero hc,add_zero,add_zero]
      exact h.outside ha hb ho ha' hab hbc hu
  · have hc : ¬ A.grid.Active c :=
      fun e => hb ⟨hb0,(radius_mono hbc).trans_lt e.2⟩
    rw [A.star.csymm a b,A.star.csymm a c,cost_zero hb,cost_zero hc,cost_zero hb]
    simp

theorem Certified.cyclic (h : A.Certified) (h0 : 0 < A.start) :
    Cyclic A.star.C A.start := by
  intro a b c ha hb hc ta tb tc
  have e1 := A.star.csymm a b c
  have e2 := A.star.csymm a c b
  have e3 := A.star.csymm b c a
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · linarith [h.ordered h0 ha hab hbc tc]
    rcases le_total a c with hac | hca
    · linarith [h.ordered h0 ha hac hcb tb]
    · linarith [h.ordered h0 hc hca hab (by linarith)]
  · rcases le_total a c with hac | hca
    · linarith [h.ordered h0 hb hba hac (by linarith)]
    rcases le_total b c with hbc | hcb
    · linarith [h.ordered h0 hb hbc hca ta]
    · linarith [h.ordered h0 hc hcb hba (by linarith)]

end LJ.Tri.Data
end
