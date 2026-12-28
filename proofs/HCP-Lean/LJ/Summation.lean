import LJ.Model

/-! Absolute convergence without a lower bound on the determinant or shortest vector. -/
noncomputable section
namespace LJ
open Filter

private def wt (i : ℤ) : ℝ := 1 / (1 + |(i : ℝ)|)^2

private lemma wt_nn : 0 ≤ wt := fun i => by unfold wt; positivity

private lemma wt_sum : Summable wt := by
  refine Summable.of_norm_bounded_eventually _ (Real.summable_one_div_int_pow.mpr
    (by decide : 1 < (2 : ℕ))) ?_
  apply Filter.eventually_cofinite.mpr
  refine (Set.finite_singleton (0 : ℤ)).subset ?_
  intro n hn
  by_contra he
  change n ≠ 0 at he
  apply hn
  rw [Real.norm_of_nonneg (wt_nn n)]
  unfold wt
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast he
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [abs_nonneg (n : ℝ), sq_abs (n : ℝ)]

private def major (s : Site) : ℝ := wt s.2.1 * (wt s.2.2.1 * wt s.2.2.2)

private lemma major_sum : Summable major := by
  apply (summable_prod_of_nonneg (f := major) (fun _ =>
    mul_nonneg (wt_nn _) (mul_nonneg (wt_nn _) (wt_nn _)))).mpr
  exact ⟨fun _ => wt_sum.mul_of_nonneg (wt_sum.mul_of_nonneg wt_sum wt_nn wt_nn)
    wt_nn (fun _ => mul_nonneg (wt_nn _) (wt_nn _)), Summable.of_finite⟩

namespace Cell
variable (C : Cell)
def invBound := ‖C.B.symm.toContinuousLinearMap‖

lemma coord_le (s : Site) (i : Fin 3) :
    |z s.2 i| ≤ C.invBound * (C.radius s + ‖C.d‖) := by
  have hl : ‖C.lat s.2‖ ≤ C.radius s + ‖C.d‖ := by
    rcases s with ⟨_|_, n⟩
    · simp [radius]
    · simpa [radius] using norm_sub_le (C.lat n + C.d) C.d
  calc
    _ = ‖z s.2 i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖z s.2‖ := norm_le_pi_norm _ i
    _ = ‖C.B.symm.toContinuousLinearMap (C.lat s.2)‖ := by simp [lat]
    _ ≤ C.invBound * ‖C.lat s.2‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (norm_nonneg _)

theorem finite_ball (R : ℝ) : {s | C.radius s ≤ R}.Finite := by
  obtain ⟨N,hN⟩ := exists_int_gt (C.invBound * (R + ‖C.d‖))
  have f := Set.finite_Icc (-N) N
  refine ((Set.finite_univ (α := Bool)).prod (f.prod (f.prod f))).subset ?_
  intro s hs
  change C.radius s ≤ R at hs
  have h (i : Fin 3) : |z s.2 i| ≤ (N : ℝ) := (C.coord_le s i).trans
    ((mul_le_mul_of_nonneg_left (add_le_add_right hs ‖C.d‖) (norm_nonneg _)).trans hN.le)
  have a (n : ℤ) (hn : |(n : ℝ)| ≤ (N : ℝ)) : n ∈ Set.Icc (-N) N :=
    abs_le.mp (by exact_mod_cast hn)
  exact ⟨Set.mem_univ _, a _ (h 0), a _ (h 1), a _ (h 2)⟩

private lemma majorize (s : Site) (hr : 1 ≤ C.radius s) :
    C.term 6 s ≤ (1 + C.invBound * (1+‖C.d‖))^6 * major s := by
  let K := 1 + C.invBound * (1+‖C.d‖)
  have hk : 0 < K := by unfold K invBound; positivity
  have hr' : 0 < C.radius s := by linarith
  have h (i : Fin 3) : 1 + |z s.2 i| ≤ K * C.radius s := by
    have h₁ : C.radius s + ‖C.d‖ ≤ (1+‖C.d‖)*C.radius s := by
      nlinarith [norm_nonneg C.d]
    have h₂ := (C.coord_le s i).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    unfold K
    linarith
  have hterm (n : ℤ) (hn : 1 + |(n : ℝ)| ≤ K * C.radius s) :
      1 / (K * C.radius s)^2 ≤ wt n := by
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hn _)
  calc
    C.term 6 s = K^6 * (1 / (K * C.radius s)^2 *
        (1 / (K * C.radius s)^2 * (1 / (K * C.radius s)^2))) := by
      unfold term
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (hterm _ (h 0))
        (mul_le_mul (hterm _ (h 1)) (hterm _ (h 2)) (by positivity) (wt_nn _))
        (by positivity) (wt_nn _)) (by positivity)

theorem summable {p : ℕ} (hp : 6 ≤ p) : Summable (C.term p) := by
  refine Summable.of_norm_bounded_eventually _
    (major_sum.mul_left ((1 + C.invBound * (1+‖C.d‖))^6)) ?_
  apply Filter.eventually_cofinite.mpr
  refine (C.finite_ball 1).subset ?_
  intro s hs
  by_contra he
  have hr : 1 ≤ C.radius s := (lt_of_not_ge he).le
  apply hs
  rw [Real.norm_of_nonneg (C.term_nonneg _ _)]
  exact (one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le zero_lt_one hr) _)
    (pow_le_pow_right₀ hr hp)).trans (C.majorize s hr)

theorem S_pos {p : ℕ} (hp : 6 ≤ p) : 0 < C.S p :=
  (C.summable hp).tsum_pos (C.term_nonneg p) (true,0) (C.term_pos p (by decide))

theorem S_eq_excluding_self {p : ℕ} (hp : p ≠ 0) :
    C.S p = ∑' s : {s : Site // s ≠ origin}, C.term p s.val := by
  symm
  apply tsum_subtype_eq_of_support_subset (s := {s : Site | s ≠ origin})
  intro i hi e
  subst i
  exact hi (C.term_origin hp)

def pair (s : Site) := C.term 12 s / 2 - C.term 6 s

theorem pair_summable : Summable C.pair :=
  ((C.summable (by decide : 6 ≤ 12)).div_const 2).sub (C.summable le_rfl)

theorem energy_eq : C.energy = ∑' s, C.pair s := by
  unfold pair energy S
  rw [Summable.tsum_sub ((C.summable (by decide : 6 ≤ 12)).div_const 2)
    (C.summable le_rfl), tsum_div_const]

end Cell
end LJ
end
