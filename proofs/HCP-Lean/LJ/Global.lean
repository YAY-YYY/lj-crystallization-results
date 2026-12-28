import LJ.Stability

/-! Passing from the three verified pieces of the finite screen to the unrestricted two-site theorem. -/
noncomputable section
namespace LJ

theorem Screen.Covered.equality (c : Screen.Covered) {p : Pos × Pos} (hp : BestHCP p)
    (C : Cell) (a : C.energy ≤ (LJ.H p.1 p.2).energy) : C.Congruent (LJ.H p.1 p.2) := by
  obtain ⟨_,r,_,l⟩ := c.regions hp C a
  exact Rigid.equality hp r l a

theorem Screen.Covered.wins (c : Screen.Covered) {p : Pos × Pos} (hp : BestHCP p) :
    Wins p.1 p.2 := by
  intro C
  refine ⟨?_,fun e => c.equality hp C e.le,fun r => r.energy_eq⟩
  by_contra! h
  exact h.ne (c.equality hp C h.le).energy_eq

theorem Screen.Covered.unique (c : Screen.Covered) : TwoSiteHCP := by
  obtain ⟨p,hp,_⟩ := hcp_unique
  refine ⟨p,c.wins hp,fun q hq => ?_⟩
  by_contra h
  exact not_le.mpr (hp q h) (hq (LJ.H p.1 p.2)).1

end LJ
end
