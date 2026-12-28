import LJ.HeatSplit

/-! Exchange of sum and restricted integral, with the origin contribution accounted for explicitly. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open MeasureTheory

def short (k : ℕ) (b : ℝ) := ∑' s, early k b s
def long (k : ℕ) (b : ℝ) := ∑' s, late k b s

variable {k : ℕ} {b : ℝ}

theorem correction_sum (k : ℕ) : HasSum (fun s => if s = origin then correction k else 0)
    (correction k) := hasSum_ite_eq origin (correction k)

theorem parts (hk : k ≤ 1) (hb : 0 < b) : Summable (early k b) ∧ Summable (late k b) ∧
    short k b + long k b = M 3 k b+correction k := by
  have h := (weight_sum le_rfl k hb).hasSum.add (correction_sum k)
  have e : HasSum (fun s => early k b s+late k b s) (M 3 k b+correction k) :=
    h.congr_fun (split hk hb)
  have s := Summable.of_nonneg_of_le (early_pos k b)
    (fun i => le_add_of_nonneg_right (late_pos k hb i)) e.summable
  have l := Summable.of_nonneg_of_le (late_pos k hb)
    (fun i => le_add_of_nonneg_left (early_pos k b i)) e.summable
  exact ⟨s,l,(s.hasSum.add l.hasSum).unique e⟩

def front (b t : ℝ) := t^2/2 * trace b t

theorem front_eq (hb : 0 < b) :
    short 0 b = ∫ t in Ioc (0:ℝ) T, front b t := by
  have d : Summable (fun s => ∫ t in Ioc (0:ℝ) T, ‖density 0 b s t‖) := by
    apply (parts (by decide : 0 ≤ 1) hb).1.congr
    intro s
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact (Real.norm_of_nonneg (density_pos _ _ _ ht.1.le)).symm
  unfold short
  change (∑' s, ∫ t in Ioc (0:ℝ) T, density 0 b s t) = _
  rw [integral_tsum_of_summable_integral_norm
    (fun s => (density_cont _ _ s).integrableOn_Ioc) d]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  simp [density,Nat.factorial,front,trace,tsum_mul_left]

theorem front_int (hb : 0 < b) : IntegrableOn (front b) (Ioc 0 T) := by
  by_contra h
  have e := front_eq hb
  rw [integral_undef h] at e
  have p : 0 < short 0 b := by
    refine (parts (by decide : 0 ≤ 1) hb).1.tsum_pos (early_pos _ _) origin ?_
    rw [early_origin _ _ (by decide)]
    norm_num [T,correction]
  exact p.ne' e

theorem sqrt_int : (∫ t in Ioc (0:ℝ) T, √t) = 1/96 := by
  simp_rw [sqrt_eq_rpow]
  rw [← intervalIntegral.integral_of_le T_pos.le,integral_rpow (.inl (by norm_num)),
    Real.rpow_add T_pos,Real.rpow_one,← sqrt_eq_rpow,Real.zero_rpow (by norm_num)]
  have s : √T = 1/4 := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by norm_num)).mp
    rw [sq_sqrt T_pos.le]
    norm_num [T]
  rw [s]
  norm_num [T]

end LJ.Ewald
end
