import LJ.Rigidity
import LJ.Locate

/-! A certified range for the best HCP reference. Squared lengths in the series include the central zero. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


open Exact

def XH (p : Pos × Pos) := p.1.val^2
def LH (p : Pos × Pos) := XH p*(1/3+p.2.val^2)

theorem real_energy (C : Cell) (e : Equiv.Perm Site) {q : Site → ℝ}
    (h : ∀ s, q s = C.radius (e s)^2) :
    Summable (fun s => V (q s)) ∧ (∑' s, V (q s)) = 2*C.energy := by
  have u (s : Site) : V (q s) = 2*C.pair (e s) := by
    rw [h,V,Cell.pair,Cell.term,Cell.term]
    ring
  simp_rw [u]
  refine ⟨(e.summable_iff.mpr C.pair_summable).mul_left 2,?_⟩
  rw [tsum_mul_left,e.tsum_eq,C.energy_eq]

theorem energy_aba (p : Pos × Pos) :
    Summable (fun s => V (Q .aba (XH p) (LH p) s)) ∧
    (∑' s, V (Q .aba (XH p) (LH p) s)) = 2*(LJ.H p.1 p.2).energy := by
  refine real_energy _ (Equiv.refl _) ?_
  intro s
  rw [LH,Q_aba,LJ.H,Equiv.refl_apply,Cell.radius_scale,mul_pow,hcp_sq,XH]

theorem hex_range {p : Pos × Pos} (hp : BestHCP p) : Range .aba (XH p) (LH p) := by
  obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ := bestHCP_box hp
  have h : 9417/10000 ≤ LH p ∧ LH p ≤ 9443/10000 := by
    unfold LH XH
    constructor
    · exact le_trans (by norm_num : (9417/10000:ℝ) ≤ 9427/10000*(1/3+6659/10000))
        (mul_le_mul d (by linarith) (by norm_num) (by positivity))
    exact (mul_le_mul e (show 1/3+p.2.val^2 ≤ 1/3+6668/10000 by linarith)
      (by positivity) (by norm_num)).trans (by norm_num)
  have i : XH p ∈ Icc (9427/10000) (9441/10000) := ⟨d,e⟩
  obtain ⟨l,u⟩ := i
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩
  · simp [c];linarith
  · rw [abs_le]; constructor <;> linarith
  rw [abs_le]; constructor <;> linarith

theorem hex_budget : Budget .aba := by
  have a : reciprocal .aba = weight 3 0 (2/3) := by
    ext s
    simp [reciprocal,R_aba,weight]
  have h3 : units 80 2000 1333 3 0 = 1445850617295380 := by
    rw [units,trial30,trial31]
  have hi := (bound (by decide) (by decide) (by decide) (by decide) (c := 3/5)
    (by norm_num) le_rfl (by norm_num) h3).2
  refine ⟨a.symm ▸ weight_sum le_rfl 0 (by norm_num : (0:ℝ) < 2/3),?_⟩
  rw [a]
  change M _ _ _ ≤ _
  exact ((M_anti le_rfl 0 (by norm_num) (by norm_num)).trans hi).trans (by norm_num [grid,tail])

end LJ.Rigid
end
