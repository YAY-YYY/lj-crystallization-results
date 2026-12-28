import LJ.Boxes
import LJ.Congruence
import LJ.Sinc

/-! Pass a finite configuration inequality to the infinite crystal. We never
require summability of the minorant, only of the function being bounded. -/
noncomputable section
namespace LJ
open Filter Finset
open scoped Topology

theorem recenter_in {n m : ℕ} {o s : Site} (ho : o ∈ cube n) (hs : s ∈ cube m) :
    Cell.recenter o s ∈ cube (n+m) := by
  rcases o with ⟨_|_,a,b,c⟩ <;> rcases s with ⟨d,i,j,k⟩ <;>
    simp only [Cell.recenter, Equiv.coe_fn_mk, cube, side, mem_product, mem_univ, true_and,
      mem_Icc, Bool.false_eq_true, if_false, if_true, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub] at * <;> omega

theorem cube_ratio (m : ℕ) :
    Tendsto (fun n : ℕ => ((cube n).card:ℝ) / (cube (n+m)).card) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro n; dsimp; omega
  have h := ((tendsto_natCast_div_add_atTop (2*(m:ℝ))).comp ht).pow 3
  rw [one_pow] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, cube_card]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), div_pow]
  ring

private theorem row_estimate (C : Cell) (f : ℝ → ℝ) (p d : Site → ℝ)
    (hp : Summable p) (pos : ∀ s, 0 ≤ p s) (hd : ∀ s, 0 ≤ d s)
    (he : ∀ s, f (C.radius s) = p s - d s)
    (o : Site) (A D : Finset Site) (hD : ∀ s ∈ D, Cell.recenter o s ∈ A) :
    ∑ i ∈ A, f ‖C.pt i - C.pt o‖ ≤ (∑' s, p s) - ∑ s ∈ D, d s := by
  let e := Cell.recenter o
  have eq (i : Site) : ‖C.pt i - C.pt o‖ = C.radius (e.symm i) := by
    rw [← dist_eq_norm_sub, ← C.recenter_dist o, show Cell.recenter o = e by rfl, e.apply_symm_apply]
  have hsub : D ⊆ A.map e.symm.toEmbedding := by
    intro s hs
    exact mem_map.mpr ⟨e s, hD s hs, e.symm_apply_apply _⟩
  have a := hp.sum_le_tsum (A.map e.symm.toEmbedding) (fun i _ => pos i)
  have b := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hd i)
  rw [sum_map] at a b
  simp_rw [eq, he]
  rw [sum_sub_distrib]
  exact sub_le_sub a b

theorem NonnegSum.periodic {f : ℝ → ℝ} (h : NonnegSum f) (C : Cell)
    (hs : Summable fun s => f (C.radius s)) : 0 ≤ ∑' s, f (C.radius s) := by
  let p (s : Site) := |f (C.radius s)|
  let d (s : Site) := p s - f (C.radius s)
  have hp : Summable p := hs.abs
  have hd : Summable d := hp.sub hs
  have hd' (s) : 0 ≤ d s := sub_nonneg.mpr (le_abs_self _)
  have he (s) : f (C.radius s) = p s - d s := by unfold d; ring
  suffices ∑' s, d s ≤ ∑' s, p s by
    unfold d at this
    rw [hp.tsum_sub hs] at this
    linarith
  apply hd.tsum_le_of_sum_le
  intro F
  let m := F.sup depth
  have hF : F ⊆ cube m := fun _ hs' => (mem_cube _ _).mpr (le_sup hs')
  have ht := (cube_ratio m).mul_const (∑ s ∈ F, d s)
  rw [one_mul] at ht
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro n
  let A := cube (n+m)
  have e (o : Site) : ∑ i ∈ A, f ‖C.pt i - C.pt o‖ ≤
      (∑' s, p s) - if o ∈ cube n then ∑ s ∈ F, d s else 0 := by
    split
    · rename_i ho
      exact row_estimate C f p d hp (fun _ => abs_nonneg _) hd' he o A F
        (fun _ hi => recenter_in ho (hF hi))
    · simpa using row_estimate C f p d hp (fun _ => abs_nonneg _) hd' he o A ∅ (by simp)
  have ht' := h A C.pt
  rw [sum_comm] at ht'
  have hin := ht'.trans (sum_le_sum fun o _ => e o)
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (cube_mono (Nat.le_add_right n m)), sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, sub_nonneg] at hin
  have hA : 0 < ((cube (n+m)).card:ℝ) := by rw [cube_card]; positivity
  rw [div_mul_eq_mul_div, div_le_iff₀' hA]
  exact hin

theorem NonnegSum.of_le {f g : ℝ → ℝ} (h : NonnegSum f)
    (he : ∀ r, 0 ≤ r → f r ≤ g r) : NonnegSum g :=
  fun s p => (h s p).trans <| sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => he _ (norm_nonneg _)

end LJ
end
