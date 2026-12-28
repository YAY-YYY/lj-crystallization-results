import LJ.Periodic
import LJ.Residual

/-! Local coordination constraints, without any density or basis reduction hypothesis. -/
noncomputable section
namespace LJ
open Finset IP

namespace Cell

def near (C : Cell) (R : ℝ) : Finset Site := (C.finite_ball R).toFinset.erase origin
@[simp] theorem mem_near {C : Cell} {R : ℝ} {s : Site} :
    s ∈ C.near R ↔ s ≠ origin ∧ C.radius s ≤ R := by simp [near]

theorem near_mono (C : Cell) {R S : ℝ} (h : R ≤ S) : C.near R ⊆ C.near S :=
  fun _ hx => mem_near.mpr ⟨(mem_near.mp hx).1, (mem_near.mp hx).2.trans h⟩

theorem radial_cost (C : Cell) {f : ℝ → ℝ} (h : NonnegSum f) {T : Finset Site}
    {L Z : ℝ} {g : Site → ℝ} (hz : ∀ s ∉ T, g s = 0)
    (hf : ∀ s, f (C.radius s) = L*C.pair s + (if s = origin then Z else 0) + g s) :
    0 ≤ L*C.energy + Z + ∑ s ∈ T, g s := by
  have hp := C.pair_summable.mul_left L
  have ho : Summable (fun s => if s = origin then Z else 0) :=
    summable_of_ne_finset_zero (s := {origin}) (by intro i hi; exact if_neg (by simpa only [mem_singleton] using hi))
  have hg := summable_of_ne_finset_zero hz
  have hs := (hp.add ho).add hg
  have he := h.periodic C (by simp_rw [hf]; exact hs)
  simp_rw [hf] at he
  rw [(hp.add ho).tsum_add hg,hp.tsum_add ho,tsum_mul_left,tsum_ite_eq,
    ← energy_eq,tsum_eq_sum hz] at he
  exact he

end Cell
namespace IP

theorem ball_bound (C : Cell) {p : Poly} {a b m : ℤ} {s L R : ℝ}
    (hs : 0 < s) (hR : 0 < R) (ha : a*s^12 = L) (hb : b*s^6 = 2*L)
    (hp : ∀ t, 0 ≤ t → 0 ≤ ev p t)
    (hi : ∀ x, 0 ≤ x → x ≤ (R/s)^2 → 0 ≤ ev (residual p a b m) x)
    (ho : ∀ x, (R/s)^2 ≤ x → 0 ≤ ev (residual p a b 0) x) :
    0 ≤ 2*L*C.energy + (atZero p 0:ℝ) + (C.near R).card*(m:ℝ) := by
  let G (r : ℝ) := 2*L*(1/r^12/2 - 1/r^6) + (if r = 0 then (atZero p 0:ℝ) else 0)
    + (if r ≠ 0 ∧ r ≤ R then (m:ℝ) else 0)
  have hG : NonnegSum G := by
    refine NonnegSum.of_le (f := fun r => K p 0 (r/s)) (g := G) (K_posSum hp s) ?_
    intro r hr
    rcases hr.eq_or_lt with e|e
    · simp [G,←e,K_zero]
    simp only [G,e.ne',if_false,ne_eq,not_false_eq_true,true_and,add_zero]
    by_cases h : r ≤ R
    · rw [if_pos h]
      exact K_bound p e hs ha hb (hi _ (sq_nonneg _)
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h hs.le) 2))
    rw [if_neg h]
    simpa using K_bound p e hs ha hb (ho _ (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (not_le.mp h).le hs.le) 2))
  have h := C.radial_cost hG (T := C.near R) (L := 2*L) (Z := atZero p 0)
    (g := fun i => if i ∈ C.near R then (m:ℝ) else 0) (by intro i hi; exact if_neg hi)
    (by intro i; simp [G,Cell.pair,Cell.term])
  rw [← sum_filter, filter_mem_eq_inter, inter_self,sum_const,nsmul_eq_mul] at h
  exact h

end IP
end LJ
end
