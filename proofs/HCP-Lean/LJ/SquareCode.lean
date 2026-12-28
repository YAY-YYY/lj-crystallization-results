import LJ.Step

/-! Integer evaluation of the face-centered cubic lattice along a fourfold axis. -/
namespace LJ.Exact

def fcQ (N e i j k : Nat) :=
  square (2*i+e) (2*N) + square (2*j+e) (2*N) + 2*square (2*k+e) (2*N)

def fcVal (N p e i j k : Nat) :=
  grid * 4^p / fcQ N e i j k ^ p

def fcSlab (N p e i : Nat) := total (2*N+1) fun j =>
  total (2*N+1) (fcVal N p e i j)

def fcPart (N p e : Nat) := total (2*N+1) (fcSlab N p e)

def fcUnits (N p : Nat) := fcPart N p 0 + fcPart N p 1

end LJ.Exact
