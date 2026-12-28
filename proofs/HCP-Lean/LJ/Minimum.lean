import LJ.Quantitative

/-! The minimum on the actual class of point sets, even when the equality case is not stipulated. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 160000


/-- Having least energy among all actual competitors. No numerical clause or uniqueness is assumed. -/
def LeastHCP (a h : ℝ) : Prop :=
  0 < a ∧ 0 < h ∧ ∀ X : Set E, IsTwoSite X → ∀ x ∈ X,
    energyAt (HCPSet a h) 0 ≤ energyAt X x

theorem hcp_admissible {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    IsTwoSite (HCPSet a h) ∧ (0:E) ∈ HCPSet a h := by
  rw [show HCPSet a h = (H ⟨a,ha⟩ ⟨h,hh⟩).points from hcp_set_eq ⟨a,ha⟩ ⟨h,hh⟩]
  exact ⟨Cell.two_site _,origin,Cell.pt_origin _⟩

theorem OptimalHCP.least {a h : ℝ} (p : OptimalHCP a h) : LeastHCP a h :=
  ⟨p.1,p.2.1,fun X t x hx => (p.2.2 X t x hx).2.1⟩

theorem least_from_optimal {a h b k : ℝ} (p : OptimalHCP a h) (w : LeastHCP b k) :
    (b,k) = (a,h) := by
  let x : Pos := ⟨a,p.1⟩
  let y : Pos := ⟨h,p.2.1⟩
  let u : Pos := ⟨b,w.1⟩
  let v : Pos := ⟨k,w.2.1⟩
  have hp : BestHCP (x,y) := wins_best ((optimal_iff x y).mp p)
  have t := hcp_admissible x.property y.property
  have f := w.2.2 _ t.1 0 t.2
  have d : (H u v).energy ≤ (H x y).energy :=
    (hcp_at_zero u v).symm.le.trans (f.trans (hcp_at_zero x y).le)
  by_cases e : (u,v) = (x,y)
  · exact congrArg (fun s : Pos × Pos => (s.1.val,s.2.val)) e
  exact (not_le.mpr (hp (u,v) e) d).elim

theorem IsTwoSite.has_pair_sum {X : Set E} (t : IsTwoSite X) {x : E} (hx : x ∈ X) :
    HasSum (fun y : {y // y ∈ X ∧ y ≠ x} => lj (dist y.val x)) (2 * energyAt X x) := by
  obtain ⟨C,r⟩ := t.present
  rw [r.energy hx]
  exact r.series hx

theorem IsTwoSite.independent {X : Set E} (t : IsTwoSite X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) : energyAt X x = energyAt X y := by
  obtain ⟨C,r⟩ := t.present
  exact (r.energy hx).trans (r.energy hy).symm

/-- A competitor is a minimizer without reference to a choice of its lattice or centre. -/
def Minimizes (X : Set E) : Prop :=
  IsTwoSite X ∧ ∀ x ∈ X, ∀ Y : Set E, IsTwoSite Y → ∀ y ∈ Y, energyAt X x ≤ energyAt Y y

theorem OptimalHCP.classify {a h : ℝ} (p : OptimalHCP a h) (X : Set E) (t : IsTwoSite X) :
    Minimizes X ↔ ∃ g : E ≃ᵢ E, g '' X = HCPSet a h := by
  constructor
  · intro r
    obtain ⟨_,l⟩ := t.present
    obtain ⟨x,hx⟩ := l.nonempty
    have s := hcp_admissible p.1 p.2.1
    obtain ⟨_,lower,equal⟩ := p.2.2 X t x hx
    exact equal.mp (le_antisymm (r.2 x hx _ s.1 0 s.2) lower)
  intro g
  refine ⟨t,fun x hx Y k y hy => ?_⟩
  rw [(p.2.2 X t x hx).2.2.mpr g]
  exact p.least.2.2 Y k y hy

end LJ
end
