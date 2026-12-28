import LJ.Price9.Result
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open Finset
open scoped Classical
namespace LJ.Stability.Bulk
set_option maxHeartbeats 1200000
def μ := sInf densities

lemma lower (X : Finset E) : μ * X.card ≤ energy X := by
  rw [μ,LJ.Stability.P9.inf_energy_per_particle]
  have h := stable_of_bdd LJ.Stability.P9.stability_levels_bddAbove X
  linarith

lemma negative {r : ℝ} (hr : 1 < r) : V r < 0 := by
  have h : 1 < r^6 := one_lt_pow₀ hr (by decide)
  have hp : 0 < r := by linarith
  unfold V
  rw [sub_neg, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show r^12 = (r^6)^2 from by ring]

def tr (v : E) : E ↪ E := ⟨fun z => z+v,fun _ _ h => add_right_cancel h⟩
lemma shift (v : E) (Y : Finset E) : energy (Y.map (tr v)) = energy Y := by
  unfold energy pairs row
  simp only [sum_map,EmbeddingLike.apply_eq_iff_eq]
  simp [tr]

lemma far (X Y : Finset E) :
    ∃ Z : Finset E, Z.card=Y.card ∧ energy Z=energy Y ∧
    ∀ x ∈ X, ∀ z ∈ Z, 1 < ‖x-z‖ := by
  obtain ⟨a,ha⟩ := (X.finite_toSet.image (fun z => ‖z‖)).bddAbove
  obtain ⟨b,hb⟩ := (Y.finite_toSet.image (fun z => ‖z‖)).bddAbove
  let v : E := EuclideanSpace.single (0 : Fin 3) (1+a+b+1 : ℝ)
  have hv : 1+a+b < ‖v‖ := by
    unfold v
    rw [EuclideanSpace.norm_single,Real.norm_eq_abs]
    linarith [le_abs_self (1+a+b+1)]
  refine ⟨Y.map (tr v),card_map _,shift v Y,?_⟩
  intro x hx z hz
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
  have h1 : ‖x‖ ≤ a := ha ⟨x,hx,rfl⟩
  have h2 : ‖y‖ ≤ b := hb ⟨y,hy,rfl⟩
  change 1 < ‖x-(y+v)‖
  have h3 := norm_sub_le (x-y) (x-(y+v))
  rw [show x-y-(x-(y+v))=v by abel] at h3
  linarith [norm_sub_le x y]

lemma merge (X Y : Finset E) (hx : X.Nonempty) (hy : Y.Nonempty) :
    ∃ Z : Finset E, Z.card=X.card+Y.card ∧ energy Z < energy X + energy Y := by
  obtain ⟨U,hu,he,hf⟩ := far X Y
  have hd : Disjoint X U := by
    refine disjoint_left.mpr ?_
    intro x h k
    have hh := hf x h x k; norm_num at hh
  have hu' : U.Nonempty := card_pos.mp (by rw [hu]; exact card_pos.mpr hy)
  have cross (A B : Finset E) (a : A.Nonempty) (b : B.Nonempty)
      (f : ∀ x ∈ A, ∀ z ∈ B, 1 < ‖x-z‖) : ∑ x ∈ A, row B V x < 0 := by
    apply sum_neg
    · intro x i
      unfold row
      apply sum_neg
      · intro y j
        have p := f x i y j
        have ne : x ≠ y := by intro e; norm_num [e] at p
        simp only [ne,if_false]
        exact negative p
      · exact b
    · exact a
  have h := cross X U hx hu' hf
  have k := cross U X hu' hx (by intro x i y j;rw [norm_sub_rev];exact hf y j x i)
  refine ⟨X ∪ U,by rw [card_union_of_disjoint hd,hu],?_⟩
  rw [← he]
  have r (x : E) : row (X∪U) V x = row X V x + row U V x := sum_union hd
  simp only [energy,pairs,sum_union hd,r,sum_add_distrib]
  linarith


lemma combine (X Y : Finset E) :
    ∃ Z : Finset E, Z.card = X.card + Y.card ∧ energy Z ≤ energy X + energy Y := by
  rcases X.eq_empty_or_nonempty with h|h
  · exact ⟨Y,by simp [h],by simp [h,energy,pairs]⟩
  rcases Y.eq_empty_or_nonempty with k|k
  · exact ⟨X,by simp [k],by simp [k,energy,pairs]⟩
  obtain ⟨Z,a,b⟩ := merge X Y h k
  exact ⟨Z,a,b.le⟩

theorem strict_finite (X : Finset E) (h : X.Nonempty) :
    μ < energy X / X.card := by
  obtain ⟨Z,hz,he⟩ := merge X X h h
  have l := lower Z
  rw [hz,Nat.cast_add] at l
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h))]
  linarith

lemma fill (n : ℕ) : ∃ Z : Finset E, Z.card = n ∧ energy Z ≤ 0 := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp [energy,pairs]⟩
  | succ n ih =>
    obtain ⟨A,h,k⟩ := ih
    obtain ⟨Z,l,p⟩ := combine A {0}
    have e : energy {0} = 0 := by simp [energy,pairs,row]
    exact ⟨Z,by simpa [h] using l,by linarith⟩

lemma copies (X : Finset E) (k r : ℕ) :
    ∃ Z : Finset E, Z.card = r + X.card*k ∧ energy Z ≤ k*energy X := by
  induction k with
  | zero => simpa using fill r
  | succ k ih =>
    obtain ⟨Y,h,b⟩ := ih
    obtain ⟨Z,l,p⟩ := combine Y X
    exact ⟨Z,by rw [l,h,Nat.mul_succ,add_assoc],by rw [Nat.cast_succ]; linarith⟩

theorem eventual_samples (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ Z : Finset E, Z.card = n ∧
        μ < energy Z / n ∧ energy Z / n < μ + ε := by
  obtain ⟨d,⟨X,hx,hd⟩,hd'⟩ := exists_lt_of_csInf_lt densities_nonempty
    (show sInf densities < μ + ε/2 from by unfold μ; linarith)
  have hc : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hx)
  have ed : d * X.card = energy X := by rw [hd,div_mul_cancel₀ _ hc.ne']
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * |d| * X.card/ε)
  refine ⟨N+1,fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le N) hn)
  let r := n % X.card
  let k := n / X.card
  have de : r + X.card*k = n := Nat.mod_add_div _ _
  have hde : (r:ℝ) + X.card*(k:ℝ) = n := by exact_mod_cast de
  have le : (r:ℝ) ≤ X.card := by exact_mod_cast (Nat.mod_lt n (card_pos.mpr hx)).le
  obtain ⟨Z,hz,hE⟩ := copies X k r
  rw [de] at hz
  have b := strict_finite Z (card_pos.mp (by rw [hz]; exact Nat.zero_lt_of_lt hn))
  rw [hz] at b
  refine ⟨Z,hz,b,?_⟩
  rw [div_lt_iff₀ hp]
  have hn' : (N:ℝ) < n := by exact_mod_cast hn
  have e := (div_lt_iff₀ he).mp (hN.trans hn')
  have h1 : -(d*(r:ℝ)) ≤ |d| * X.card := by
    rw [← neg_mul]
    exact mul_le_mul (neg_le_abs _) le (Nat.cast_nonneg _) (abs_nonneg _)
  have h2 : k * energy X = d * n - d * r := by rw [← ed,← hde];ring
  linarith [mul_lt_mul_of_pos_right hd' hp]


def fixed (n : ℕ) : Set ℝ := {q | ∃ X : Finset E, X.card = n ∧ q = energy X / n}

theorem finite_limit : Filter.Tendsto (fun n : ℕ => sInf (fixed n)) Filter.atTop
    (nhds μ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,h⟩ := eventual_samples ε he
  apply Filter.eventually_atTop.2
  refine ⟨N+1,fun n hn => ?_⟩
  obtain ⟨Z,z,_,k⟩ := h n (le_trans (Nat.le_succ N) hn)
  have l : μ ∈ lowerBounds (fixed n) := by
    rintro q ⟨Y,y,rfl⟩
    rw [← y]
    exact (strict_finite Y (card_pos.mp (by rw [y]; omega))).le
  have b : energy Z / n ∈ fixed n := ⟨Z,z,rfl⟩
  have lo := le_csInf (show (fixed n).Nonempty from ⟨_,b⟩) l
  have hi := (csInf_le (show BddBelow (fixed n) from ⟨_,l⟩) b).trans_lt k
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith

/-- Local competitors and a boundary loss: the last step of the one-ball
argument. The estimate from geometry is an explicit separate hypothesis. -/
theorem one_window (h : ℝ) (trial : μ ≤ h)
    (patch : ℕ → Finset E) (err : ℕ → ℝ)
    (large : Filter.Tendsto (fun i => (patch i).card) Filter.atTop Filter.atTop)
    (vanish : Filter.Tendsto err Filter.atTop (nhds 0))
    (replace : ∀ i, energy (patch i) / (patch i).card ≤ sInf (fixed (patch i).card) + err i)
    (geom : ∀ i, h ≤ energy (patch i) / (patch i).card + err i) :
    μ = h := by
  apply le_antisymm trial
  have t := ((finite_limit.comp large).add vanish).add vanish
  simp only [add_zero] at t
  apply ge_of_tendsto t
  exact Filter.Eventually.of_forall (fun i => (geom i).trans (add_le_add_right (replace i) _))


def crossing (X U : Finset E) := energy U + energy (X \ U) - energy X

theorem replace_patch (X U : Finset E) (sub : U ⊆ X) (nonempty : U.Nonempty)
    (opt : ∀ Y : Finset E, Y.card = X.card → energy X ≤ energy Y) :
    energy U / U.card ≤ sInf (fixed U.card) + crossing X U / U.card := by
  have h : (fixed U.card).Nonempty := ⟨_,U,rfl,rfl⟩
  rw [← sub_le_iff_le_add]
  refine le_csInf h ?_
  rintro q ⟨Y,e,rfl⟩
  obtain ⟨Z,hz,z⟩ := combine Y (X \ U)
  rw [e,Nat.add_comm,card_sdiff_add_card_eq_card sub] at hz
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold crossing
  linarith [opt Z hz]

theorem local_crystallization (h : ℝ) (trial : μ ≤ h)
    (X U : ℕ → Finset E) (sub : ∀ i, U i ⊆ X i) (hn : ∀ i, (U i).Nonempty)
    (opt : ∀ i, ∀ Y : Finset E, Y.card = (X i).card → energy (X i) ≤ energy Y)
    (large : Filter.Tendsto (fun i => (U i).card) Filter.atTop Filter.atTop)
    (boundary : Filter.Tendsto (fun i => crossing (X i) (U i) / (U i).card)
      Filter.atTop (nhds 0))
    (error : ℕ → ℝ) (small : Filter.Tendsto error Filter.atTop (nhds 0))
    (geom : ∀ i, h ≤ energy (U i) / (U i).card + error i) : μ = h := by
  apply le_antisymm trial
  have t := ((finite_limit.comp large).add boundary).add small
  simp only [add_zero] at t
  apply ge_of_tendsto t
  exact Filter.Eventually.of_forall fun i => (geom i).trans
    (add_le_add_right (replace_patch (X i) (U i) (sub i) (hn i) (opt i)) _)

theorem bulk_bound :
    Filter.Tendsto (fun n : ℕ => sInf (fixed n)) Filter.atTop (nhds (-B)) ∧
    -8.874620143434042 < -B ∧
    ∀ X : Finset E, X.Nonempty → -B < energy X / X.card := by
  have hm : μ = -B := LJ.Stability.P9.inf_energy_per_particle
  rw [← hm]
  exact ⟨finite_limit,LJ.Stability.P9.energy_density_lower_bound,strict_finite⟩

#print axioms bulk_bound
#print axioms local_crystallization
#print axioms replace_patch
#print axioms merge
#print axioms strict_finite
#print axioms eventual_samples
#print axioms finite_limit
#print axioms one_window
end LJ.Stability.Bulk
namespace LJ.Stability.Bulk
def marginal (X U : Finset E) (x : E) : ℝ := row U V x / 2 + row (X \ U) V x

theorem marginal_sum (X U : Finset E) (sub : U ⊆ X) :
    ∑ x ∈ U, marginal X U x = energy U - crossing X U := by
  let Y := X \ U
  have hd : Disjoint U Y := disjoint_sdiff
  have u : U ∪ Y = X := union_sdiff_of_subset sub
  have all (x : E) : row (U ∪ Y) V x = row U V x + row Y V x := sum_union hd
  have sym : ∑ x ∈ Y, row U V x = ∑ x ∈ U, row Y V x := by
    unfold row
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    by_cases e : x = y
    · subst y; rfl
    · simp only [e, Ne.symm e, if_false, norm_sub_rev y x]
  have eq : energy X = energy U + energy Y + ∑ x ∈ U, row Y V x := by
    rw [← u]
    simp only [energy,pairs,sum_union hd,all,sum_add_distrib,sym]
    ring
  unfold marginal crossing
  rw [sum_add_distrib,← sum_div,eq]
  change energy U + (∑ x ∈ U, row Y V x) = energy U - (energy U + energy Y - _)
  ring

theorem rare_bad (h K : ℝ) (trial : μ ≤ h)
    (X U D : ℕ → Finset E) (sub : ∀ i, U i ⊆ X i) (hn : ∀ i, (U i).Nonempty)
    (bad : ∀ i, D i ⊆ U i)
    (opt : ∀ i, ∀ Y : Finset E, Y.card = (X i).card → energy (X i) ≤ energy Y)
    (large : Filter.Tendsto (fun i => (U i).card) Filter.atTop Filter.atTop)
    (rare : Filter.Tendsto (fun i => ((D i).card:ℝ) / (U i).card) Filter.atTop (nhds 0))
    (e : ℕ → ℝ) (small : Filter.Tendsto e Filter.atTop (nhds 0))
    (rows : ∀ i, ∀ x ∈ U i, h - e i - (if x ∈ D i then K else 0) ≤ marginal (X i) (U i) x) :
    μ = h := by
  apply le_antisymm trial
  have t := ((finite_limit.comp large).add small).add (rare.mul_const K)
  simp only [zero_mul,add_zero] at t
  apply ge_of_tendsto t
  apply Filter.Eventually.of_forall
  intro i
  have hp : 0 < ((U i).card:ℝ) := by exact_mod_cast card_pos.mpr (hn i)
  have bound := replace_patch (X i) (U i) (sub i) (hn i) (opt i)
  have p := sum_le_sum (s:=U i) (rows i)
  have f : (U i).filter (fun x => x ∈ D i) = D i := by
    ext x
    simp only [mem_filter,and_iff_right_of_imp (show x ∈ D i → x ∈ U i from fun a => bad i a)]
  rw [sum_sub_distrib,← sum_filter,f,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    marginal_sum _ _ (sub i)] at p
  have q := div_le_div_of_nonneg_right p hp.le
  rw [sub_div, mul_div_cancel_left₀ _ hp.ne',sub_div, mul_div_right_comm] at q
  simp only [Function.comp_apply]
  linarith

#print axioms marginal_sum
#print axioms rare_bad
end LJ.Stability.Bulk

