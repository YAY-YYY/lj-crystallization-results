import LJ.Equality
import LJ.HexBalance
import LJ.CubicBalance

/-! Local stability covers all orientations. Only the hexagonal branch can attain the global comparison energy. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


variable {S : Stack} {C : Cell} {b : Bool} {m : Kind} {X L : ℝ} {p : Pos × Pos}

theorem stability (r : S.Represents C) (h : Screen.Local S b)
    (k : kind S b = m) (e : Equilibrium m X L) :
    (∑' s, V (Q m X L s)) + N m ((chart S b m).strain m X L)/20 ≤ 2*C.energy := by
  have t := screen_near h X L
  rw [k] at t
  obtain ⟨G,f,g⟩ := actual_rep r b
  have l (s : Site) : lengthSq m X L ((chart S b m).strain m X L) s = C.radius (f s)^2 := by
    rw [actual_length,g,G.norm_map,Cell.radius]
  obtain ⟨a,u⟩ := real_energy C f l
  exact (rigidity e (Chart.controlled e.range (t.small e.range)) t a).trans_eq u

theorem only_hex (hp : BestHCP p) (r : S.Represents C) (h : Screen.Local S b)
    (a : C.energy ≤ (LJ.H p.1 p.2).energy) : kind S b = .aba := by
  by_contra t
  have l := stability r h rfl (Cubic.equilibrium t)
  have k := N_pos (kind S b) ((chart S b (kind S b)).strain (kind S b) FCC.X FCC.X)
  linarith only [l,k,a,Cubic.strict t,bestHCP_sharp hp]

theorem equality (hp : BestHCP p) (r : S.Represents C) (h : Screen.Local S b)
    (a : C.energy ≤ (LJ.H p.1 p.2).energy) : C.Congruent (LJ.H p.1 p.2) := by
  have l := stability r h (only_hex hp r h a) (Hex.equilibrium hp)
  rw [(energy_aba p).2] at l
  apply congruent_of_zero hp r (b := b)
  exact le_antisymm (by linarith only [l,a]) (N_pos _ _)

end LJ.Rigid
end
