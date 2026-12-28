import LJ.PanelProof
import LJ.Parameters

/-! A canonical enumeration of a square of rows. The table equality checks each of the 246 coefficient vectors. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

open Finset

def square (n : ℕ) := side n ×ˢ side n
def span13 : List ℤ := [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6]
def sites13 : List Row := span13 ×ˢ span13
abbrev Entry := Bool × Row
def pick (r : Row) := decide (0 < r.1 ∨ (r.1 = 0 ∧ 0 < r.2))
def atIJ (r : Row) : List Entry := if pick r then [(false,r),(true,r)] else [(true,r)]
def stencil := sites13.flatMap atIJ
def key (e : Entry) : Bool :=
  if e.1 then decide ((e.2.1 = 0 ∨ e.2.1 = 1) ∧ (e.2.2 = 0 ∨ e.2.2 = 1))
  else decide (e.2 = (1,0) ∨ e.2 = (0,1) ∨ e.2 = (1,-1))

def coeffs (e : Entry) : Vec ℤ :=
  let i := e.2.1
  let j := e.2.2
  if e.1 then ⟨i*(i-1),j*(j-1),1-i-j,i,j,i*j⟩ else ⟨i^2,j^2,0,0,0,i*j⟩

def splitSigns (c : Vec ℤ) : Term :=
  (⟨c.x.toNat,c.y.toNat,c.j.toNat,c.m.toNat,c.n.toNat,c.d.toNat⟩,
   ⟨(-c.x).toNat,(-c.y).toNat,(-c.j).toNat,(-c.m).toNat,(-c.n).toNat,(-c.d).toNat⟩)
def entry (e : Entry) := splitSigns (coeffs e)

theorem span_eq : span13.toFinset = side 6 := by decide +kernel

theorem sites13_eq : sites13.toFinset = square 6 := by
  rw [square,← span_eq]
  ext ⟨i,j⟩
  simp [sites13,List.mem_product]

theorem sites13_nodup : sites13.Nodup :=
  List.Nodup.product (by decide +kernel : span13.Nodup) (by decide +kernel : span13.Nodup)

set_option maxRecDepth 50000 in
theorem first_seven : stencil.filter key = [
    (true,0,0),(false,0,1),(true,0,1),(false,1,-1),(false,1,0),(true,1,0),(true,1,1)] := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem all_rows : (stencil.filter fun e => !key e).map entry = rows := by
  decide +kernel

end LJ.Screen
end
