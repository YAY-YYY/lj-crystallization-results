import LJ.Inversion
import LJ.Frame

/-! The two-layer formula with real parameters, without relying on a privileged cell or atom label. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 2400000


/-- Equilateral planar rows with an offset of one third in an odd layer. -/
def layerPoint (a h e : ℝ) (n : Z3) : E :=
  let r := (n.1:ℝ)+e/3
  let s := (n.2.1:ℝ)+e/3
  xyz (a*(r+s/2)) (a*(√3*s/2)) (a*(h*(2*n.2.2+e)))

/-- The scaled HCP set of the statement, where the conventional ratio c/a is 2h. -/
def HCPSet (a h : ℝ) := range (layerPoint a h 0) ∪ range (layerPoint a h 1)

theorem hcp_set_eq (a h : Pos) : HCPSet a.val h.val = (H a h).points := by
  have point (b : Bool) (n : Z3) :
      (H a h).pt (b,n) = layerPoint a.val h.val (flag (b,n)) n := by
    rw [H,Cell.pt_scale,hcp_pt]
    ext i
    fin_cases i <;> simp [layerPoint,rowX,rowY,layer]
  ext x
  constructor
  · rintro (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact ⟨(false,n),point false n⟩
    exact ⟨(true,n),point true n⟩
  rintro ⟨⟨b,n⟩,rfl⟩
  cases b
  · exact .inl ⟨n,(point false n).symm⟩
  exact .inr ⟨n,(point true n).symm⟩

def OptimalHCP (a h : ℝ) : Prop :=
  0 < a ∧ 0 < h ∧
  ∀ X : Set E, IsTwoSite X → ∀ x ∈ X,
    Summable (fun y : {y // y ∈ X ∧ y ≠ x} => lj (dist y.val x)) ∧
    energyAt (HCPSet a h) 0 ≤ energyAt X x ∧
    (energyAt X x = energyAt (HCPSet a h) 0 ↔ ∃ g : E ≃ᵢ E, g '' X = HCPSet a h)

theorem optimal_iff (a h : Pos) : OptimalHCP a.val h.val ↔ Wins a h := by
  rw [OptimalHCP,hcp_set_eq,← set_wins_iff]
  exact ⟨fun u => u.2.2,fun v => ⟨a.property,h.property,v⟩⟩

theorem unlabelled (t : TwoSiteHCP) : ∃! p : ℝ × ℝ, OptimalHCP p.1 p.2 := by
  obtain ⟨⟨a,h⟩,w,v⟩ := t
  refine ⟨(a.val,h.val),(optimal_iff a h).mpr w,?_⟩
  rintro ⟨x,y⟩ f
  let X : Pos := ⟨x,f.1⟩
  let Y : Pos := ⟨y,f.2.1⟩
  exact congrArg (fun s : Pos × Pos => (s.1.val,s.2.val)) (v (X,Y) ((optimal_iff X Y).mp f))

theorem optimal_strict {a h : ℝ} (w : OptimalHCP a h) {X : Set E} (p : IsBravais X)
    {x : E} (hx : x ∈ X) : energyAt (HCPSet a h) 0 < energyAt X x := by
  let A : Pos := ⟨a,w.1⟩
  let H' : Pos := ⟨h,w.2.1⟩
  change energyAt (HCPSet A.val H'.val) 0 < _
  rw [hcp_set_eq,Cell.at_zero]
  exact strict_bravais_of_wins ((optimal_iff A H').mp w) p hx

end LJ
end
