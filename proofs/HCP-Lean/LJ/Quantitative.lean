import LJ.FineEnergy
import LJ.Unlabelled

/-! Converting the checked axial estimates into outward bounds in the physical normalization. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 120000


def Enclosure (a h : ℝ) : Prop :=
  a ∈ Icc (97127385934/10^11) (97127385938/10^11) ∧
  h ∈ Icc (81638165246/10^11) (81638165248/10^11) ∧
  energyAt (HCPSet a h) 0 ∈ Icc (-(861107045939/10^11)) (-(861107045935/10^11))

theorem wins_best {a h : Pos} (w : Wins a h) : BestHCP (a,h) := by
  obtain ⟨p,hp,_⟩ := hcp_unique
  by_cases e : (a,h) = p
  · rw [e]; exact hp
  exact (not_le.mpr (hp (a,h) e) (w (H p.1 p.2)).1).elim

theorem hcp_at_zero (x y : Pos) : energyAt (HCPSet x.val y.val) 0 = (H x y).energy :=
  (congrArg (fun X => energyAt X 0) (hcp_set_eq x y)).trans (Cell.at_zero _)

theorem Ewald.Values.enclose_best (v : Ewald.Values) (x y : Pos) (g : BestHCP (x,y)) :
    Enclosure x.val y.val := by
  have b := v.energy g
  refine ⟨v.scale g,v.height g,?_⟩
  rw [hcp_at_zero]
  exact b

theorem Ewald.Values.enclosure (v : Ewald.Values) {a h : ℝ} (p : OptimalHCP a h) :
    Enclosure a h :=
  v.enclose_best ⟨a,p.1⟩ ⟨h,p.2.1⟩
    (wins_best ((optimal_iff ⟨a,p.1⟩ ⟨h,p.2.1⟩).mp p))

theorem Enclosure.manuscript {a h : ℝ} (c : Enclosure a h) :
    h ∈ Icc (816381652103/10^12) (816381652897/10^12) ∧
    energyAt (HCPSet a h) 0 ∈ Icc (-(8611070463120040/10^15)) (-(8611070455762281/10^15)) := by
  obtain ⟨_,⟨l,r⟩,⟨u,v⟩⟩ := c
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

end LJ
end
