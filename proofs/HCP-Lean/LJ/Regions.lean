import LJ.ApplyScreen
import LJ.FCCBest

/-! A single presentation type and an untruncated quantitative neighborhood for each competitor. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

variable {P : Plane} {A B : Cap} {v : R6} {q : Bool}

def Defect (P : Plane) (A : Cap) (sq : Bool) :=
  debt (params P A A.g) sq

def Local (S : Stack) (sq : Bool) :=
  Defect S.P S.A sq + Defect S.P S.B sq ≤ 897/100000

theorem debt_pos (v : R6) (s : Bool) : 0 ≤ debt v s := by
  unfold debt
  positivity

theorem OutsideOrClose.low {y : ℝ} (a : OutsideOrClose v y) : -(8629/1000) ≤ y := by
  rcases a with h|⟨s,h⟩
  · linarith
  · linarith [debt_pos v s]

theorem OutsideOrClose.close {y : ℝ} (a : OutsideOrClose v y) (b : y < -(8593/1000)) :
    ∃ q, -(8629/1000)+4*debt v q ≤ y := a.resolve_left (not_le.mpr b)

theorem near_bound (h : debt v q ≤ 897/100000) :
    Within 848000 1038000 v.x ∧ Within 848000 1038000 v.y ∧
    Within 848000 1038000 v.j ∧ Within 848000 1038000 v.m ∧
    Within 848000 1038000 v.n ∧ Within 848000 1038000 (if q then W v else Z v) := by
  let w := if q then W v else Z v
  have e (x : ℝ) (hx : (x/G-943/1000)^2 ≤ 897/100000) :
      Within 848000 1038000 x := by
    norm_num [G] at hx
    norm_num [Within]
    constructor <;> nlinarith
  have k : (v.x/G-943/1000)^2+(v.y/G-943/1000)^2+(v.j/G-943/1000)^2+
      (v.m/G-943/1000)^2+(v.n/G-943/1000)^2+(w/G-943/1000)^2 ≤ 897/100000 := h
  refine ⟨e _ ?_,e _ ?_,e _ ?_,e _ ?_,e _ ?_,e w ?_⟩ <;>
    linarith only [k,sq_nonneg (v.x/G-943/1000),sq_nonneg (v.y/G-943/1000),
      sq_nonneg (v.j/G-943/1000),sq_nonneg (v.m/G-943/1000),
      sq_nonneg (v.n/G-943/1000),sq_nonneg (w/G-943/1000)]

theorem close_unclip (e : debt (clipped P A) q ≤ 897/100000) : clip A = A.g := by
  rcases le_total A.g 1 with h|h
  · exact min_eq_left h
  have b := near_bound e
  have j := b.2.2.1.2
  have m := b.2.2.2.1.2
  norm_num [clipped,params,clip,min_eq_right h,q1,Plane.loc,G] at j m
  exfalso
  nlinarith [P.al,sq_nonneg (P.a-2*A.X P),sq_nonneg (A.Y P)]

theorem no_mix (e : debt (clipped P A) false ≤ 897/100000)
    (f : debt (clipped P B) true ≤ 897/100000) : False := by
  obtain ⟨a,b,_,_,_,c⟩ := near_bound e
  obtain ⟨_,_,l,m,n,t⟩ := near_bound f
  have d : (clipped P A).d = (clipped P B).d := rfl
  simp only [Within,Bool.false_eq_true,if_false,if_true,Z,W,Nat.cast_ofNat] at a b c l m n t
  linarith

theorem combine {x y : ℝ} (a : OutsideOrClose (clipped P A) x)
    (b : OutsideOrClose (clipped P B) y) (h : x+y < -(1722212/100000)) :
    ∃ sq, Defect P A sq + Defect P B sq ≤ 897/100000 := by
  obtain ⟨i,hi⟩ := a.close (by linarith [b.low])
  obtain ⟨j,hj⟩ := b.close (by linarith [a.low])
  have s : debt (clipped P A) i+debt (clipped P B) j ≤ 897/100000 := by linarith
  have l : debt (clipped P A) i ≤ 897/100000 := by linarith [debt_pos (clipped P B) j]
  have r : debt (clipped P B) j ≤ 897/100000 := by linarith [debt_pos (clipped P A) i]
  have z : i = j := by
    cases i <;> cases j
    · rfl
    · exact False.elim (no_mix l r)
    · exact False.elim (no_mix r l)
    · rfl
  refine ⟨i,?_⟩
  unfold clipped at s
  rw [close_unclip l,close_unclip r,← z] at s
  exact s

theorem Covered.regions (c : Covered) {p : Pos × Pos} (hp : BestHCP p)
    (C : Cell) (e : C.energy ≤ (LJ.H p.1 p.2).energy) :
    ∃ S : Stack, S.Represents C ∧ ∃ sq, Local S sq := by
  have h := e.trans_lt (bestHCP_sharp hp)
  obtain ⟨S,r,a,b,i⟩ := reduce C (by linarith)
  obtain ⟨ca,cb⟩ := both_clear r (by linarith)
  obtain ⟨m,w,t⟩ := c.plane S.P
  exact ⟨S,r,combine (t _ ca a) (t _ cb b) ((i _ _ w).trans_lt (by linarith))⟩

end LJ.Screen
end
