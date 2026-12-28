import LJ.Minimum

/-! Translation periods and the two distinct orbits of a minimizing crystal. -/
noncomputable section
namespace LJ
open Set Real
set_option maxHeartbeats 200000


def IsPeriod (X : Set E) (t : E) : Prop := ∀ x : E, x ∈ X ↔ x+t ∈ X

theorem shift_coset {L : Submodule ℤ E} {t : E} (ht : t ∈ L) (u : E) :
    IsPeriod (coset L u) t := by
  intro x
  change x-u ∈ L ↔ x+t-u ∈ L
  rw [show x+t-u=x-u+t by abel]
  exact ⟨fun s => L.add_mem s ht,fun s => by simpa using L.sub_mem s ht⟩

theorem shift_both {L : Submodule ℤ E} {t : E} (ht : t ∈ L) (u v : E) :
    IsPeriod (coset L u ∪ coset L v) t :=
  fun x => or_congr (shift_coset ht u x) (shift_coset ht v x)

theorem in_doubled {L : Submodule ℤ E} {u v t : E} (h : IsPeriod (coset L u ∪ coset L v) t)
    (nt : t ∉ L) : (v-u)+(v-u) ∈ L := by
  have a := (h u).mp (.inl (show u-u ∈ L by simp))
  have b := (h v).mp (.inr (show v-v ∈ L by simp))
  change u+t-u ∈ L ∨ u+t-v ∈ L at a
  change v+t-u ∈ L ∨ v+t-v ∈ L at b
  simp only [add_sub_cancel_left,nt,false_or,or_false] at a b
  rw [show (v-u)+(v-u)=(v+t-u)-(u+t-v) by abel]
  exact L.sub_mem b a

theorem reflection_of_doubled {L : Submodule ℤ E} {u v : E}
    (h : (v-u)+(v-u) ∈ L) {x z : E}
    (hx : x ∈ coset L u ∪ coset L v) (hz : z ∈ coset L u ∪ coset L v) :
    z+z-x ∈ coset L u ∪ coset L v := by
  have r : (z-u)+(z-u) ∈ L := by
    rcases hz with t|t
    · exact L.add_mem t t
    rw [show (z-u)+(z-u)=(z-v)+(z-v)+((v-u)+(v-u)) by abel]
    exact L.add_mem (L.add_mem t t) h
  rcases hx with k|k
  · left
    change z+z-x-u ∈ L
    rw [show z+z-x-u=(z-u)+(z-u)-(x-u) by abel]
    exact L.sub_mem r k
  right
  change z+z-x-v ∈ L
  rw [show z+z-x-v=(z-u)+(z-u)-((v-u)+(v-u))-(x-v) by abel]
  exact L.sub_mem (L.sub_mem r h) k

theorem two_orbits {a h : Pos} {X : Set E} {L : Submodule ℤ E} {u v : E}
    (e : X = coset L u ∪ coset L v) {g : E ≃ᵢ E} (f : g '' X = (H a h).points) :
    ∀ t, IsPeriod X t ↔ t ∈ L := by
  subst X
  intro t
  refine ⟨fun k => ?_,fun ht => shift_both ht u v⟩
  by_contra nt
  have d := in_doubled k nt
  have c : 0 ∈ g '' (coset L u ∪ coset L v) := by
    rw [f];exact ⟨origin,Cell.pt_origin _⟩
  have y : (H a h).d ∈ g '' (coset L u ∪ coset L v) := by
    rw [f];exact ⟨(true,0),by simp⟩
  obtain ⟨z,hz,zz⟩ := c
  obtain ⟨x,hx,xx⟩ := y
  apply hole_lacks_opposite a h
  rw [← f]
  exact ⟨_,reflection_of_doubled d hx hz,by rw [reflect_map,zz,xx];simp⟩

/-- Every full two-coset presentation of a minimizer uses the entire translation group.
In particular the minimizer has two distinct atom orbits modulo translations. -/
theorem OptimalHCP.primitive {a h : ℝ} (p : OptimalHCP a h) {X : Set E} (s : Minimizes X)
    {L : Submodule ℤ E} {u v : E} (e : X = coset L u ∪ coset L v) :
    ∀ t, IsPeriod X t ↔ t ∈ L := by
  obtain ⟨g,f⟩ := (p.classify X s.1).mp s
  exact two_orbits e (f.trans (hcp_set_eq ⟨a,p.1⟩ ⟨h,p.2.1⟩))

end LJ
end
