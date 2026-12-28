import LJ.Tight.Budget

/-! The three checkable parts of the separation certificate imply Budget. -/
namespace LJ.Stability.Bond.Refined.Cert
open Finset
open scoped Classical RealInnerProductSpace


theorem anchor_norm {n : E} (hn : ‖n‖ = 1) : ‖d • n‖ = d := by
  rw [norm_smul,Real.norm_eq_abs,hn,mul_one,abs_of_pos d_pos]

theorem cosine_constraint {n : E} {Y : Finset E} (hy : Ready n Y)
    {z : E} (hz : z ∈ Y.erase (d • n)) : 2*d*cosine z n ≤ ‖z‖ := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hz
  have hp := d_pos.trans_le (hy.radial z hm)
  have hh := pow_le_pow_left₀ d_pos.le (hy.sep z hm _ hy.anchor hne) 2
  rw [norm_sub_sq_real,inner_smul_right,anchor_norm hy.unit] at hh
  rw [cosine,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [hh]

theorem near {ps : List Row} (hv : ps.all valid = true)
    (hc : costOK ps = true) (hu : Covers ps)
    {n : E} {Y : Finset E} (hy : Ready n Y) (h7 : ∀ z ∈ Y, ‖z‖ ≤ 7) :
    (∑ z ∈ Y.erase (d • n), pay 1 n z) ≤ 782.7 := by
  have hh := total_bound hv hy.unit hy.sep hy.radial
  rw [← sum_erase_add Y _ hy.anchor,cosine_anchor hy.unit,anchor_norm hy.unit,← deq] at hh
  apply (mul_le_mul_iff_of_pos_left Tp).mp
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) ((le_sub_iff_add_le.mpr hh).trans (cost hc))
  intro z hz
  have hm := (mem_erase.mp hz).2
  exact res_ge hu (hy.radial z hm) (h7 z hm)
    (cosine_le hy.unit (d_pos.trans_le (hy.radial z hm))) (cosine_constraint hy hz)

theorem budget {ps : List Row} (hv : ps.all valid = true)
    (hc : costOK ps = true) (hu : Covers ps) : Budget := by
  intro n X hx
  let Y := X.filter (fun z => ‖z‖ ≤ 7)
  let Z := (X.erase (d • n)).filter (fun z => ¬ ‖z‖ ≤ 7)
  have hy : Ready n Y :=
    ⟨hx.unit,mem_filter.mpr ⟨hx.anchor,by rw [anchor_norm hx.unit];norm_num [d]⟩,
      sep_sub hx.sep (filter_subset _ _),
      fun z hz => hx.radial z (mem_filter.mp hz).1⟩
  have hz : Z ⊆ X := (filter_subset _ _).trans (erase_subset _ _)
  have hm := near hv hc hu hy (fun z hz => (mem_filter.mp hz).2)
  have ht := tail hx.unit (sep_sub hx.sep hz)
    (fun z hm => le_of_not_ge (mem_filter.mp hm).2)
  rw [← sum_filter_add_sum_filter_not _ (fun z => ‖z‖ ≤ 7),filter_erase]
  exact (add_le_add hm ht).trans (by norm_num)

end LJ.Stability.Bond.Refined.Cert
