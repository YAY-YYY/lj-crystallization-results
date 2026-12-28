import LJ.Layers
import LJ.LayerBound

/-! Reindexing the absolutely convergent energy by a single integer layer number. -/
noncomputable section
namespace LJ

abbrev Row := ℤ × ℤ
def label : (ℤ × Row) ≃ Site where
  toFun s := (decide (s.1%2 = 1),s.2.2,s.2.1,s.1/2)
  invFun s := (2*s.2.2.2+(if s.1 then 1 else 0),s.2.2.1,s.2.1)
  left_inv := by
    rintro ⟨k,j,i⟩
    simp
    split <;> omega
  right_inv := by
    rintro ⟨b,i,j,k⟩
    cases b <;> simp; omega

namespace Plane

def item (P : Plane) (x y z : ℝ) (r : Row) := V (P.loc x y r.2 r.1 + z^2)
def sum (P : Plane) (x y z : ℝ) := ∑' r, P.item x y z r

theorem offset (P : Plane) (r : Row) (v : E) :
    V (‖P.point r.2 r.1 + v‖^2) = P.item (v 0) (v 1) (v 2) r := by
  rw [xyz_sq]
  simp [point,item,loc]

theorem item_neg (P : Plane) (x y z : ℝ) (r : Row) :
    P.item (-x) (-y) z r = P.item x y z (-r) := by
  unfold item loc
  simp only [Prod.snd_neg,Prod.fst_neg,Int.cast_neg]
  congr 1
  ring

theorem sum_neg (P : Plane) (x y z : ℝ) : P.sum (-x) (-y) z = P.sum x y z := by
  simp only [sum,item_neg]
  exact (Equiv.neg Row).tsum_eq _

end Plane

namespace Stack
variable (S : Stack)

def shift (m : ℤ) := (↑(m/2) : ℝ) • S.period + if m%2 = 1 then S.A.vec S.P false else 0
def layerTerm (s : ℤ × Row) := V (‖S.pt (label s)‖^2)
def layerSum (m : ℤ) := ∑' r : Row, S.layerTerm (m,r)

theorem layerTerm_eq (m : ℤ) (r : Row) :
    S.layerTerm (m,r) = S.P.item (S.shift m 0) (S.shift m 1) (S.shift m 2) r := by
  rw [layerTerm,← Plane.offset]
  simp [pt,label,shift,add_assoc]

theorem pair_eq {C : Cell} {e : Equiv.Perm Site} {G : E ≃ₗᵢ[ℝ] E}
    (h : ∀ s, S.pt s = G (C.pt (e s))) (s : ℤ × Row) :
    S.layerTerm s = 2*C.pair (e (label s)) := by
  rw [layerTerm,h,G.norm_map,Cell.pair, Cell.term, Cell.term, V,Cell.radius]
  ring

variable {S} {C : Cell}
theorem Represents.sum (h : S.Represents C) : Summable S.layerTerm := by
  obtain ⟨G,e,h⟩ := h
  have he := (e.summable_iff.mpr C.pair_summable).mul_left 2
  exact (label.summable_iff.mpr he).congr (fun s => (S.pair_eq h s).symm)

theorem Represents.layers (h : S.Represents C) : Summable S.layerSum := h.sum.prod

theorem Represents.energy (h : S.Represents C) : ∑' m, S.layerSum m = 2*C.energy := by
  unfold layerSum
  rw [← h.sum.tsum_prod]
  obtain ⟨G,e,h⟩ := h
  simp_rw [S.pair_eq h]
  rw [tsum_mul_left,C.energy_eq]
  exact congrArg (fun y : ℝ => 2*y) ((label.trans e).tsum_eq C.pair)

theorem Represents.atLayer (h : S.Represents C) (m : ℤ) :
    Summable (S.P.item (S.shift m 0) (S.shift m 1) (S.shift m 2)) := by
  have e := h.sum.prod_factor m
  simp only [layerTerm_eq] at e
  exact e

end Stack
end LJ
end
