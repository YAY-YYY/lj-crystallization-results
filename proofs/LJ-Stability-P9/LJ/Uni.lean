import LJ.Clip
import LJ.Sign

/-! Kernel-checked univariate signs on closed finite intervals and a last ray. -/
namespace LJ.Uni
open LJ.Pack LJ.IP Set

def subst (u v : P) : Poly → P × P
  | [] => (0,1)
  | a::p =>
    let (r,d) := subst u v p
    let q := d*v
    (int a*q + u*r,q)

theorem subst_sound {e : Cfg} {t : Point} {u v : P} {x y : ℝ}
    (hu : Rep e t u x) (hv : Rep e t v y) (hy : 0 < y) (p : Poly) :
    ∃ d : ℝ, 0 < d ∧ Rep e t (subst u v p).2 d ∧
      Rep e t (subst u v p).1 (ev p (x/y)*d) := by
  induction p with
  | nil => exact ⟨1,one_pos,rep_one,by simpa only [ev,zero_mul,subst] using (rep_zero (e:=e) (t:=t))⟩
  | cons a p ih =>
    obtain ⟨d,hd,hd',hr⟩ := ih
    refine ⟨d*y,mul_pos hd hy,hd'.mul hv,?_⟩
    apply (((rep_int a).mul (hd'.mul hv)).add (hu.mul hr)).congr
    rw [ev]
    field_simp
    ring

def panel (e : Cfg) (p : Poly) (a b c d : ℕ) :=
  check e (subst (nat a + nat b * X e) (nat c + nat d * X e) p).1

theorem panel_sound {e : Cfg} {p : Poly} {a b c d : ℕ}
    (h : panel e p a b c d = true) (x : ℝ) (hx : 0 ≤ x) (hv : 0 < c + d*x) :
    0 ≤ ev p ((a+b*x)/(c+d*x)) := by
  have hu := (rep_nat (e:=e) (t:=(x,0,0)) a).add ((rep_nat b).mul rep_X)
  have hv' := (rep_nat (e:=e) (t:=(x,0,0)) c).add ((rep_nat d).mul rep_X)
  obtain ⟨r,hr,_,he⟩ := subst_sound hu hv' hv p
  exact nonneg_of_mul_nonneg_left (he.nonneg ⟨hx,le_rfl,le_rfl⟩ h) hr

def band (e : Cfg) (p : Poly) (d a b : ℕ) := decide (a < b) && panel e p a b d d

theorem band_sound {e : Cfg} {p : Poly} {a b d : ℕ} (hd : 0 < d)
    (h : band e p d a b = true) : ∀ x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d), 0 ≤ ev p x := by
  simp only [band,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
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
  have he := panel_sound h.2 t ht (by positivity)
  have heq : ((a:ℝ)+b*t)/(d+d*t) = x := by
    rw [div_eq_iff (by positivity)]
    unfold t
    have h₁ := sub_pos.mpr hb
    field_simp
    ring
  rw [heq] at he
  exact he

def cover (e : Cfg) (p : Poly) (d : ℕ) (r : Option ℕ) : ℕ → List ℕ → Bool
  | a, [] => match r with
    | none => panel e p a d d 0
    | some b => band e p d a b
  | a, b::xs => band e p d a b && cover e p d r b xs

theorem cover_sound {e : Cfg} {p : Poly} {a d : ℕ} {r : Option ℕ} {xs : List ℕ}
    (hd : 0 < d) (h : cover e p d r a xs = true) (x : ℝ) (hx : (a:ℝ)/d ≤ x)
    (hr : ∀ b, r = some b → x ≤ (b:ℝ)/d) : 0 ≤ ev p x := by
  induction xs generalizing a with
  | nil =>
    cases r with
    | none =>
      have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
      have hh : panel e p a d d 0 = true := h
      have he := panel_sound hh (x - a/d) (sub_nonneg.mpr hx) (by push_cast; linarith)
      push_cast at he
      convert he using 2
      field_simp
    | some b => exact band_sound hd (a := a) (b := b) h x ⟨hx,hr _ rfl⟩
  | cons b xs ih =>
    simp only [cover,Bool.and_eq_true] at h
    rcases le_total x ((b:ℝ)/d) with hl|hl
    · exact band_sound hd h.1 x ⟨hx,hl⟩
    exact ih h.2 hl

end LJ.Uni
