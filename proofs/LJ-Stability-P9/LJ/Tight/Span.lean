import LJ.Tight.Param

/-! Close both missing endpoints and join certified intervals. -/
namespace LJ.Stability.Bond.Refined.Cert
open Finset
open scoped Classical RealInnerProductSpace

open LJ.Pack

variable {e : Cfg} {t : Point} {l h : ℤ} {X Z : P} {x z : ℝ}

theorem cont_total (ps : List Row) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun u => total ps (f u) (g u)) := by
  induction ps with
  | nil => simp [total];exact continuous_const
  | cons p ps ih =>
    have hc : Continuous (fun u => atom p (f u) (g u)) := by
      unfold atom
      dsimp only
      unfold term m0 m1 m2 H
      fun_prop
    simp only [total,List.map_cons,List.sum_cons]
    exact hc.add ih

theorem cont_res (ps : List Row) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun u => res ps (f u) (g u)) := by
  have hc := cont_total ps hf hg
  unfold res
  fun_prop

theorem cont_angle (h : ℤ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun u => angle h (f u) (g u)) := by
  unfold angle top
  split <;> fun_prop

theorem extended {ps : List Row} (hl : l < h) (hi : ps.all (allowed l h) = true)
    (j : ℕ) (hj : j < 2) (hp : passed ps l h j = true)
    {u v : ℝ} (hu : u ∈ Cell.unit.domain) (hv : v ∈ (Cell.mk j 2).domain) :
    0 ≤ res ps (radius l h u) (angle h (radius l h u) v) := by
  have hr : Continuous (radius l h) := by unfold radius;fun_prop
  refine Cell.extend (w:=Cell.unit) (show 0 < (1:ℕ) by decide)
    (g:=fun t => res ps (radius l h t) (angle h (radius l h t) v))
    (cont_res ps hr (cont_angle h hr continuous_const)) ?_ u hu
  intro p hp0
  refine Cell.extend (w:=Cell.mk j 2) hj
    (g:=fun t => res ps (radius l h (Cell.unit.atVal p))
      (angle h (radius l h (Cell.unit.atVal p)) t))
    (cont_res ps continuous_const (cont_angle h continuous_const continuous_id')) ?_ v hv
  intro q hq0
  exact passed_nonneg hl hi j hp hp0 hq0

theorem unit_mem {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : u ∈ Cell.unit.domain := by
  simpa [Cell.unit,Cell.domain] using And.intro hu hu'

theorem radius_surj (hl : l < h) (hx : (l:ℝ) ≤ x) (hx' : x ≤ h) :
    ∃ u ∈ Cell.unit.domain, radius l h u = x := by
  have hp := sub_pos.mpr (Int.cast_lt.mpr hl : (l:ℝ) < h)
  refine ⟨(x-l)/((h:ℝ)-l),unit_mem (div_nonneg (sub_nonneg.mpr hx) hp.le)
    ((div_le_one hp).mpr (sub_le_sub_right hx' _)),?_⟩
  unfold radius
  field_simp
  ring

theorem angle_surj (h : ℤ) {s : ℝ} (hx : D ≤ x) (hs : -1 ≤ s) (hs' : s ≤ 1)
    (hu : 2*D*s ≤ x) :
    ∃ v ∈ Cell.unit.domain, angle h x v = s := by
  have hd := Dp
  have hl : 0 ≤ top h x := by
    unfold top
    have hp := hd.trans_le hx
    split <;> positivity
  have hh : s ≤ top h x := by
    unfold top
    split
    · rw [le_div_iff₀ (by positivity),mul_comm]
      exact hu
    · exact hs'
  have hp : 0 < 1+top h x := by linarith
  refine ⟨(s+1)/(1+top h x),unit_mem (div_nonneg (by linarith) hp.le)
    ((div_le_one hp).mpr (by linarith)),?_⟩
  rw [angle,div_mul_cancel₀ _ hp.ne',add_sub_cancel_right]

def Span (ps : List Row) (l h : ℤ) : Prop :=
  ∀ x s : ℝ, D ≤ x → l ≤ x → x ≤ h → -1 ≤ s → s ≤ 1 → 2*D*s ≤ x → 0 ≤ res ps x s

theorem span {ps : List Row} (hs : segment ps l h = true) : Span ps l h := by
  simp only [segment,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hl,hi⟩,h₀⟩,h₁⟩ := hs
  intro x s hd hx hx' hh hh' hu
  obtain ⟨u,hu',rfl⟩ := radius_surj hl hx hx'
  obtain ⟨v,hv,rfl⟩ := angle_surj h hd hh hh' hu
  rcases Cell.split (w:=Cell.unit) (show 0 < (1:ℕ) by decide) hv with h|h
  · exact extended hl hi 0 (by decide) h₀ hu' h
  · exact extended hl hi 1 (by decide) h₁ hu' h

theorem Span.join {ps : List Row} {m : ℤ} (h₀ : Span ps l m) (h₁ : Span ps m h) :
    Span ps l h := by
  intro x s hd hx hx' hh hh' hu
  rcases le_total x (m:ℝ) with he|he
  · exact h₀ x s hd hx he hh hh' hu
  · exact h₁ x s hd he hx' hh hh' hu

def chain (ps : List Row) (h : ℤ) : ℤ → List ℤ → Bool
  | l,[] => segment ps l h
  | l,m::ms => segment ps l m && chain ps h m ms

theorem chain_sound (ps : List Row) (l h : ℤ) (ms : List ℤ) (he : chain ps h l ms = true) :
    Span ps l h := by
  induction ms generalizing l with
  | nil => exact span he
  | cons m ms ih =>
    rw [chain,Bool.and_eq_true] at he
    exact (span he.1).join (ih _ he.2)

theorem Span.covers {ps : List Row} (h : Span ps D O) : Covers ps :=
  fun x s hx => h x s hx hx

end LJ.Stability.Bond.Refined.Cert
