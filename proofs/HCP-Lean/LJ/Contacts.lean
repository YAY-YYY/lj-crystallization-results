import LJ.Reduction

/-! Realizing all the test distances by sites of the original crystal. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

def q0 (P : Plane) (i j : ℤ) := P.loc 0 0 i j
def q1 (P : Plane) (A : Cap) (g : ℝ) (i j : ℤ) :=
  P.loc (-A.X P) (-A.Y P) i j + g^2

structure Clear (P : Plane) (A : Cap) : Prop where
  same : ∀ i j, (i,j) ≠ ((0,0):Row) → 760384/1000000 ≤ q0 P i j
  next : ∀ i j, 760384/1000000 ≤ q1 P A A.g i j

variable {S : Stack} {C : Cell}

theorem stack_sep (b : S.Represents C) (he : C.energy ≤ -(861/100)) {s : Site}
    (hs : s ≠ origin) : 760384/1000000 ≤ ‖S.pt s‖^2 := by
  obtain ⟨g,e,t⟩ := b
  have eq : e origin = origin := by
    apply C.pt_inj
    apply g.injective
    rw [← t,S.origin_eq,C.pt_origin,map_zero]
  have h := Cell.separated he (show e s ≠ origin by rwa [← eq,e.injective.ne_iff])
  rw [t,g.norm_map]
  change 872/1000 < ‖C.pt (e s)‖ at h
  nlinarith

theorem clear_cap (b : S.Represents C) (he : C.energy ≤ -(861/100))
    (k : ℤ) (hk : k%2 = 1) (A : Cap) (r : Bool) (h : S.shift k = A.vec S.P r) : Clear S.P A := by
  constructor
  · intro i j hij
    have q := stack_sep b he (s:=(false,i,j,0)) (by simpa [origin] using hij)
    simpa [Stack.pt,Plane.point,xyz_sq,q0,Plane.loc] using q
  intro i j
  have main (l n : ℤ) : 760384/1000000 ≤ ‖S.P.point l n + A.vec S.P r‖^2 := by
    have f := stack_sep b he (s:=label (k,n,l)) (by simp [label,hk,origin])
    rw [← h]
    simpa [label,Stack.pt,Stack.shift,hk,add_assoc] using f
  by_cases e : A.flip = true
  · have f := main i j
    rw [xyz_sq] at f
    simp only [PiLp.add_apply,Plane.point,Cap.vec,xyz₀,xyz₁,xyz₂,e,sgn,if_true,
      neg_one_mul,zero_add] at f
    cases r <;> simpa [q1,Plane.loc] using f
  · have f := main (-i) (-j)
    rw [xyz_sq] at f
    unfold q1 Plane.loc
    simp only [PiLp.add_apply,Plane.point,Cap.vec,xyz₀,xyz₁,xyz₂,e,sgn,if_false,
      Bool.false_eq_true,one_mul,zero_add,Int.cast_neg] at f
    cases r <;> norm_num at f <;> linarith only [f]

theorem both_clear (b : S.Represents C) (he : C.energy ≤ -(861/100)) :
    Clear S.P S.A ∧ Clear S.P S.B :=
  ⟨clear_cap b he 1 (by decide) _ false S.shift_one,
   clear_cap b he (-1) (by decide) _ true S.shift_neg⟩

def clip (A : Cap) := min A.g 1

theorem clip_low (A : Cap) : 382/1000 < clip A :=
  lt_min A.low (by norm_num)

theorem clip_pos (A : Cap) : 0 < clip A :=
  lt_trans (by norm_num) (clip_low A)

theorem Clear.clipped {P : Plane} {A : Cap} (a : Clear P A) (i j : ℤ) :
    760384/1000000 ≤ q1 P A (clip A) i j := by
  rcases le_total A.g 1 with h|h
  · rw [clip,min_eq_left h]; exact a.next i j
  rw [clip,min_eq_right h,q1]
  linarith [P.loc_nonneg (-A.X P) (-A.Y P) i j]

end LJ.Screen
end
