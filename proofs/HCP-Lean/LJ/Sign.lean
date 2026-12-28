import LJ.IntPoly
import LJ.Model

/-! Soundness of the sign checker. All finite panels include their two endpoints. -/
noncomputable section
namespace LJ.IP
open Set

def ev : Poly → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x*ev p x

theorem ev_cont (p : Poly) : Continuous (ev p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

@[simp] theorem ev_plus (p q : Poly) (x : ℝ) : ev (plus p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons a p ih => cases q <;> simp [plus,ev,ih]; ring

@[simp] theorem ev_times (c : ℤ) (p : Poly) (x : ℝ) : ev (times c p) x = c * ev p x := by
  induction p with
  | nil => simp [ev,times]
  | cons a p ih => simp [ev,times,ih]; ring

@[simp] theorem ev_lin (a b : ℤ) (p : Poly) (x : ℝ) :
    ev (lin a b p) x = (a + b*x) * ev p x := by
  simp [lin,ev]; ring

@[simp] theorem ev_triple (p : Poly) (x : ℝ) : ev (triple p) x = x^3 * ev p x := by
  simp [triple,ev]; ring

theorem ev_good {p : Poly} (h : good p = true) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev p x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_nonneg (Int.cast_nonneg.mpr h.1) (mul_nonneg hx (ih h.2))

theorem ev_hom (p : Poly) (a b c d : ℤ) (t : ℝ) (ht : 0 < c + d*t) :
    0 < ev (hom a b c d p).2 t ∧
    ev (hom a b c d p).1 t = ev p ((a+b*t)/(c+d*t)) * ev (hom a b c d p).2 t := by
  induction p with
  | nil => simp [hom, ev]
  | cons x p ih =>
    simp only [hom, ev_lin, ev_plus, ev_times, ev, ih.2]
    refine ⟨mul_pos ht ih.1, ?_⟩
    field_simp
    ring

theorem hom_nonneg {p : Poly} {a b c d : ℤ} (h : good (hom a b c d p).1 = true)
    (t : ℝ) (ht : 0 ≤ t) (hd : 0 < c + d*t) : 0 ≤ ev p ((a+b*t)/(c+d*t)) := by
  obtain ⟨hp,he⟩ := ev_hom p a b c d t hd
  exact nonneg_of_mul_nonneg_left (he ▸ ev_good h ht) hp

theorem band_nonneg {p : Poly} {a b d : ℕ} (hd : 0 < d) (h : band p d a b = true) :
    ∀ x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d), 0 ≤ ev p x := by
  simp only [band, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hab : (a:ℝ)/d < (b:ℝ)/d := div_lt_div_of_pos_right (by exact_mod_cast h.1) hp
  suffices hsub : Ico ((a:ℝ)/d) ((b:ℝ)/d) ⊆ {x | 0 ≤ ev p x} by
    have hc := closure_minimal hsub (isClosed_le continuous_const (ev_cont p))
    rw [closure_Ico hab.ne] at hc
    exact fun _ hx => hc hx
  intro x hx
  have ha := (div_le_iff₀ hp).mp hx.1
  have hb := (lt_div_iff₀ hp).mp hx.2
  let t := (x*d-a)/(b-x*d)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  have he := hom_nonneg h.2 t ht (by push_cast; positivity)
  push_cast at he
  have heq : ((a:ℝ)+b*t)/(d+d*t) = x := by
    rw [div_eq_iff (by positivity)]
    unfold t
    have h₁ := sub_pos.mpr hb
    field_simp
    ring
  rw [heq] at he
  exact he

theorem ray_nonneg {p : Poly} {a d : ℕ} (hd : 0 < d) (h : lastRay p d a = true) :
    ∀ x : ℝ, (a:ℝ)/d ≤ x → 0 ≤ ev p x := by
  intro x hx
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  unfold lastRay at h
  have he := hom_nonneg h (x - a/d) (sub_nonneg.mpr hx) (by push_cast; linarith)
  push_cast at he
  convert he using 2
  field_simp

theorem cover_sound {p : Poly} {a d : ℕ} {r : Option ℕ} {xs : List ℕ}
    (hd : 0 < d) (h : cover p d r a xs = true) (x : ℝ) (hx : (a:ℝ)/d ≤ x)
    (hr : ∀ b, r = some b → x ≤ (b:ℝ)/d) : 0 ≤ ev p x := by
  induction xs generalizing a with
  | nil =>
    cases r with
    | none => exact ray_nonneg hd h x hx
    | some b => exact band_nonneg hd (a := a) (b := b) h x ⟨hx,hr _ rfl⟩
  | cons b xs ih =>
    simp only [cover, Bool.and_eq_true] at h
    rcases le_total x ((b:ℝ)/d) with e|e
    · exact band_nonneg hd h.1 x ⟨hx,e⟩
    exact ih h.2 e

theorem spec_sound {p : Poly} {d : ℕ} {xs : List ℕ}
    (hd : 0 < d) (h : cover p d none 0 xs = true) :
    ∀ x, 0 ≤ x → 0 ≤ ev p x :=
  fun x hx => cover_sound hd h x (by simpa using hx) (by simp)

end LJ.IP
end
