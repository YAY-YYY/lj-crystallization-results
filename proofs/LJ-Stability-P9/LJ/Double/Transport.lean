import LJ.Q.Ledger

namespace LJ.Q
open LJ.Tri LJ.Edge LJ.Pack

variable {M : Mesh} {U V : Budget} {r : Index} {b : Box}

theorem Covered.transport (h : Covered M U r b) (he : U.side = V.side) :
    Covered M V r b := by
  induction h with
  | free ok => exact .free ok
  | charge ok funds =>
    refine .charge ok ?_
    intro hb s hs x y z ha
    simpa only [cycle,he] using funds hb s hs x y z ha
  | split i _ _ ihl ihr => exact .split i ihl ihr

theorem Complete.transport (h : Complete M U) (he : U.side = V.side) :
    Complete M V :=
  fun r hr => (h r hr).transport he
end LJ.Q
