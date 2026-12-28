import LJ.FineSums
import LJ.ExponentialTail

/-! Combining the certified finite calculations and the two separate tail estimates. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open Code

def Verified (j k n : ℕ) : Prop :=
  Code.total 34 j k false = n ∧ Code.total 34 j k (high j) = n

private theorem bounds3 {k n : ℕ} (hk : k ≤ 1) (h : Verified 3 k n) :
    short k B+(n:ℝ)/G ≤ M 3 k B+correction k ∧
    M 3 k B+correction k ≤ short k B+((n:ℝ)+657018)/G+slack*M 3 k B := by
  have v := bracket 34 3 k
  rw [h.1,h.2] at v
  rw [show aim 3 k = late k B by rfl,
    show (2*(2*34+1)^3:ℕ)=657018 by rfl,Nat.cast_ofNat] at v
  have t := tail hk B_mem
  have e := (parts hk B_pos).2.2
  constructor <;> linarith only [e,v.1,v.2,t.1,t.2]

private theorem bounds6 {k n : ℕ} (h : Verified 6 k n) :
    (n:ℝ)/G ≤ M 6 k B ∧
    M 6 k B ≤ ((n:ℝ)+657018)/G+LJ.tail 34 6 k B (3/5) := by
  have v := bracket 34 6 k
  rw [h.1,h.2] at v
  rw [show aim 6 k = weight 6 k B by rfl,
    show (2*(2*34+1)^3:ℕ)=657018 by rfl,Nat.cast_ofNat] at v
  have a := moment_tail (by decide : 3 ≤ 6) k B_pos (by norm_num : (0:ℝ)<3/5) le_rfl
    (by norm_num [B]) (by decide : 4 ≤ 34)
  exact ⟨v.1.trans ((weight_sum (by decide) k B_pos).sum_le_tsum _
    (fun i _ => weight_nn _ _ B_pos i)),a.trans (add_le_add v.2 le_rfl)⟩

/-- The four moments, each with outward rounding. -/
structure Values : Prop where
  m30 : M 3 0 B ∈ Icc (1445896947414/10^11) (1445896947415/10^11)
  m31 : M 3 1 B ∈ Icc (723575762293/10^11) (723575762300/10^11)
  m60 : M 6 0 B ∈ Icc (1213912946367/10^11) (1213912946369/10^11)
  m61 : M 6 1 B ∈ Icc (607483117728/10^11) (607483117730/10^11)

theorem values_of_checks
    (a : Verified 3 0 14417989781066613198320)
    (b : Verified 3 1 7225499639583784362522)
    (c : Verified 6 0 12139129463673787406286)
    (d : Verified 6 1 6074831177280788568028) : Values := by
  constructor
  · have h := bounds3 (by decide) a
    norm_num [correction,slack,G,T] at h
    constructor <;> linarith only [h.1,h.2,short_base.1,short_base.2]
  · have h := bounds3 (by decide) b
    norm_num [correction,slack,G] at h
    constructor <;> linarith only [h.1,h.2,short_first.1,short_first.2]
  · have h := bounds6 c
    obtain ⟨u,v⟩ := h
    exact ⟨le_trans (by norm_num [G]) u, v.trans (by norm_num [LJ.tail,B,G])⟩
  have h := bounds6 d
  obtain ⟨u,v⟩ := h
  exact ⟨le_trans (by norm_num [G]) u, v.trans (by norm_num [LJ.tail,B,G])⟩

end LJ.Ewald
end
