import LJ.Stencil
import LJ.Seven

/-! Every coefficient gives exactly the stated squared length, including the sign of the shear. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

variable {P : Plane} {A : Cap}

def actual (P : Plane) (A : Cap) (g : ℝ) (e : Entry) :=
  if e.1 then q1 P A g e.2.1 e.2.2 else q0 P e.2.1 e.2.2

theorem signed_len (c : Vec ℤ) (v : R6) :
    len (splitSigns c) v = (c.x:ℝ)*v.x+(c.y:ℝ)*v.y+(c.j:ℝ)*v.j+(c.m:ℝ)*v.m+(c.n:ℝ)*v.n+(c.d:ℝ)*v.d := by
  have h (n : ℤ) : (n.toNat:ℝ)-(-n).toNat = n := by
    exact_mod_cast Int.toNat_sub_toNat_neg n
  unfold len act splitSigns
  dsimp only
  linarith only [congrArg (fun a : ℝ => a*v.x) (h c.x),
    congrArg (fun a : ℝ => a*v.y) (h c.y),
    congrArg (fun a : ℝ => a*v.j) (h c.j),
    congrArg (fun a : ℝ => a*v.m) (h c.m),
    congrArg (fun a : ℝ => a*v.n) (h c.n),
    congrArg (fun a : ℝ => a*v.d) (h c.d)]

theorem entry_eq (P : Plane) (A : Cap) (g : ℝ) (e : Entry) :
    len (entry e) (params P A g) = (G:ℝ)*actual P A g e := by
  rw [entry,signed_len]
  rcases e with ⟨b,i,j⟩
  cases b <;>
    simp [coeffs,params,actual,q0,q1,Plane.X,Plane.Y,Plane.D,Plane.loc,Cap.X,Cap.Y] <;> ring

theorem len_min (h : Clear P A) : ∀ t ∈ rows, 760384 ≤ len t (clipped P A) := by
  intro t ht
  rw [← all_rows] at ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  rw [clipped,entry_eq]
  have b : 760384/1000000 ≤ actual P A (clip A) e := by
    rcases e with ⟨c,i,j⟩
    cases c
    · refine h.same i j ?_
      rintro eq
      have g : (false,i,j) ∈ stencil := (List.mem_filter.mp he).1
      rw [eq] at g
      obtain ⟨r,hr,hg⟩ := List.mem_flatMap.mp g
      by_cases k : pick r = true
      · simp [atIJ,k] at hg
        subst r
        simp [pick] at k
      · simp [atIJ,k] at hg
    · exact h.clipped i j
  norm_num [G]
  linarith

theorem seven_eq (P : Plane) (A : Cap) (g : ℝ) :
    ((stencil.filter key).map fun e => V (actual P A g e)).sum = seven (params P A g) := by
  rw [first_seven,seven,W_eq,Z_eq]
  have hg := gp.ne'
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,actual,Bool.false_eq_true,
    if_true,if_false,params,mul_div_cancel_left₀ _ hg]
  have hx : q0 P 1 0 = P.X := by simp [q0,Plane.loc,Plane.X]
  have hy : q0 P 0 1 = P.Y := by simp [q0,Plane.loc,Plane.Y]
  rw [hx,hy]
  ring

theorem table_sum (P : Plane) (A : Cap) (g : ℝ) :
    (stencil.map fun e => V (actual P A g e)).sum =
      seven (params P A g)+sumV rows (params P A g) := by
  rw [← ((List.filter_append_perm key stencil).map (fun e => V (actual P A g e))).sum_eq,
    List.map_append,List.sum_append,seven_eq,sumV,← all_rows,List.map_map]
  have hg := gp.ne'
  simp only [Function.comp_def,entry_eq,mul_div_cancel_left₀ _ hg]

end LJ.Screen
end
