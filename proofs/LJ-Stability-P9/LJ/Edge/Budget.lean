import LJ.Cyclic

/-! An optional extension for estimates attached to an ordered edge.
These lemmas are independent of the unconditional five-term certificate. -/
noncomputable section
namespace LJ.Edge
open Finset LJ.Stability
open scoped Classical

structure Budget where
  side : Cost
  charge : ℝ → ℝ

namespace Budget
variable (U : Budget)

def Valid (d : ℝ) : Prop :=
  ∀ (X : Finset E), Sep d X → ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (∑ z ∈ X, corner U.side x y z) ≤ U.charge ‖x-y‖

def mirror : Budget := ⟨fun r s w => U.side r w s,U.charge⟩

def average : Budget := ⟨fun r s w => (U.side r s w + U.side r w s)/2,U.charge⟩

def add (J : Budget) : Budget :=
  ⟨fun r s w => U.side r s w + J.side r s w, fun r => U.charge r + J.charge r⟩

def weight (l : ℝ → ℝ) : Budget :=
  ⟨fun r s w => l r * U.side r s w, fun r => l r * U.charge r⟩

def dilate (q : ℝ) : Budget :=
  ⟨fun r s w => U.side (q*r) (q*s) (q*w), fun r => U.charge (q*r)⟩

def blank : Budget := ⟨fun _ _ _ => 0,fun _ => 0⟩

def combine : List Budget → Budget
  | [] => blank
  | J::Js => J.add (combine Js)

variable {U} {J : Budget} {d q : ℝ}

theorem of_erase (h : ∀ X : Finset E, Sep d X → ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (∑ z ∈ (X.erase x).erase y, U.side ‖x-y‖ ‖x-z‖ ‖y-z‖) ≤ U.charge ‖x-y‖) :
    U.Valid d := by
  intro X hs x hx y hy ne
  rw [← sum_erase_add X _ hx,← sum_erase_add (X.erase x) _ (mem_erase.mpr ⟨ne.symm,hy⟩)]
  have eq : ∑ z ∈ (X.erase x).erase y, corner U.side x y z =
      ∑ z ∈ (X.erase x).erase y, U.side ‖x-y‖ ‖x-z‖ ‖y-z‖ := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hyz,hxz⟩ := mem_erase.mp hz
    simp [corner,ne,hyz.symm,(mem_erase.mp hxz).1]
  rw [eq]
  simpa [corner] using h X hs x hx y hy ne

theorem valid_blank : blank.Valid d := by
  intro X _ x _ y _ _
  simp [blank,corner]

theorem Valid.mirror (hu : U.Valid d) : U.mirror.Valid d := by
  intro X hs x hx y hy hxy
  have h := hu X hs y hy x hx hxy.symm
  rw [norm_sub_rev y x] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun z _ => ?_
  by_cases a : z = x
  · simp [a,corner]
  by_cases b : z = y
  · simp [b,corner]
  simp [corner,Budget.mirror,hxy,hxy.symm,a,Ne.symm a,b,Ne.symm b,norm_sub_rev y x]

theorem Valid.add (hu : U.Valid d) (hj : J.Valid d) : (U.add J).Valid d := by
  intro X hs x hx y hy hxy
  have h := add_le_add (hu X hs x hx y hy hxy) (hj X hs x hx y hy hxy)
  rw [← sum_add_distrib] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun z _ => ?_
  unfold corner
  split <;> simp [Budget.add]

theorem Valid.weight (hu : U.Valid d) {l : ℝ → ℝ} (hl : ∀ r, d ≤ r → 0 ≤ l r) :
    (U.weight l).Valid d := by
  intro X hs x hx y hy hxy
  have h := mul_le_mul_of_nonneg_left (hu X hs x hx y hy hxy)
    (hl _ (hs x hx y hy hxy))
  rw [mul_sum] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun z _ => ?_
  unfold corner
  split <;> simp [Budget.weight]

theorem Valid.average (hu : U.Valid d) : U.average.Valid d := by
  have h := (hu.add hu.mirror).weight (l := fun _ => 1/2) (by intros; norm_num)
  have eq : U.average = (U.add U.mirror).weight (fun _ => 1/2) := by
    simp only [Budget.average,Budget.add,Budget.mirror,Budget.weight]
    congr 1
    · funext x y z; ring
    · funext x; ring
  rwa [eq]

theorem valid_combine {Us : List Budget} (h : ∀ u ∈ Us, u.Valid d) :
    (combine Us).Valid d := by
  induction Us with
  | nil => exact valid_blank
  | cons u us ih =>
    exact (h u List.mem_cons_self).add (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem Valid.dilate (hu : U.Valid d) (hq : 1 ≤ q) : (U.dilate q).Valid d := by
  intro X hs x hx y hy ne
  have hp := zero_lt_one.trans_le hq
  let f : E → E := fun x => q • x
  have hi : Function.Injective f := smul_right_injective E hp.ne'
  have eq (x y : E) : ‖f x - f y‖ = q * ‖x-y‖ := by
    simp [f,← smul_sub,norm_smul,Real.norm_of_nonneg hp.le]
  have hsep : Sep d (X.image f) := by
    intro a ha b hb hn
    obtain ⟨a,haX,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hbX,rfl⟩ := mem_image.mp hb
    rw [eq]
    exact (hs _ haX _ hbX (fun g => hn (congrArg f g))).trans
      (le_mul_of_one_le_left (norm_nonneg _) hq)
  have h := hu _ hsep _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)
    (fun g => ne (hi g))
  rw [sum_image (fun _ _ _ _ hh => hi hh),eq] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun z _ => ?_
  simp only [corner,Budget.dilate,hi.eq_iff,eq]

theorem Valid.bound (hu : U.Valid d) {X : Finset E} (hs : Sep d X) :
    (∑ x ∈ X, cone U.side X x) ≤ pairs X U.charge := by
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  by_cases hxy : x = y
  · subst y; simp [corner]
  · rw [if_neg hxy]
    exact hu _ hs _ hx _ hy hxy

end Budget
end LJ.Edge
end
