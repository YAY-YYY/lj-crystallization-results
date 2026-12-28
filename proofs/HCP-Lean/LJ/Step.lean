import LJ.Exact

namespace LJ.Exact

theorem total_step {f : Nat → Nat} {n a b : Nat} (h : total n f = a) (e : f n = b) :
    total (n+1) f = a+b := by rw [← h, ← e]; rfl

end LJ.Exact
