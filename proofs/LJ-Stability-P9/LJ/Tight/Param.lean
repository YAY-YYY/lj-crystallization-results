import LJ.Tight.Test

/-! Coordinates for the packed tests. -/
namespace LJ.Stability.Bond.Refined.Cert
open Finset
open scoped Classical RealInnerProductSpace

open LJ.Pack

variable {e : Cfg} {t : Point} {l h : ℤ} {X Z : P} {x z : ℝ}

noncomputable def radius (l h : ℤ) (u : ℝ) := l*(1-u)+(h:ℝ)*u
noncomputable def top (h : ℤ) (x : ℝ) := if h ≤ 2*D then x/(2*D) else 1
noncomputable def angle (h : ℤ) (x v : ℝ) := v*(1+top h x) - 1

theorem rep_rad (ht : pointOK t) (l h : ℤ) :
    Rep cfg t (rad l h) (radius l h (Cell.unit.atVal t.1) * (1+t.1)) := by
  apply ((rep_int l).add ((rep_int h).mul rep_X)).congr
  simp only [radius,Cell.unit,Cell.atVal,Cell.den,Nat.cast_zero,Nat.cast_one,
    zero_add,one_mul]
  have hp : 0 < 1+t.1 := by linarith [ht.1]
  field_simp

theorem rep_base : Rep cfg t base (1+t.1) := rep_one.add rep_X

theorem rep_upper (h : ℤ) (hx : Rep cfg t X (x*z)) (hz : Rep cfg t Z z) :
    Rep cfg t (upper h X Z) (top h x * (2*D*z)) := by
  unfold upper top
  split
  · apply hx.congr
    have hp := Dp
    field_simp
    ring
  · apply ((rep_int (2*D)).mul hz).congr
    push_cast
    ring

theorem rep_py (j : ℕ) :
    Rep cfg t (py j) ((j:ℝ)+(j+1:ℝ)*t.2.1) := by
  apply ((rep_int (↑j)).add ((rep_int (↑j+1)).mul rep_Y)).congr
  push_cast
  rfl

theorem rep_angle (ht : pointOK t) (h : ℤ) (j : ℕ)
    (hx : Rep cfg t X (x*z)) (hz : Rep cfg t Z z) :
    let U := int (2*D)*Z
    let W := 2*U*(1+Pack.Y cfg)
    let V := py j * (U + upper h X Z) - W
    let w := 2*(2*D*z)*(1+t.2.1)
    Rep cfg t W w ∧ Rep cfg t V (angle h x ((Cell.mk j 2).atVal t.2.1) * w) := by
  have hu : Rep cfg t (int (2*D)*Z) (2*D*z) :=
    ((rep_int _).mul hz).congr (by push_cast; rfl)
  have hw := ((rep_num 2).mul hu).mul (rep_one.add rep_Y)
  refine ⟨hw,?_⟩
  apply (((rep_py j).mul (hu.add (rep_upper h hx hz))).sub hw).congr
  simp only [angle,Cell.atVal,Cell.den,Nat.cast_ofNat]
  have hp : 0 < 1+t.2.1 := by linarith [ht.2.1]
  field_simp
  ring

theorem radius_mem {u : ℝ} (hl : l < h) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (l:ℝ) ≤ radius l h u ∧ radius l h u ≤ (h:ℝ) := by
  have hp : (l:ℝ) ≤ h := Int.cast_le.mpr hl.le
  unfold radius
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hp hu.1]
  · linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hu.2)]

theorem at_unit {p : ℝ} (hp : 0 ≤ p) :
    Cell.unit.atVal p ∈ Set.Icc (0:ℝ) 1 := by
  simp only [Cell.unit,Cell.atVal,Cell.den,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,Set.mem_Icc]
  exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩

theorem passed_nonneg {ps : List Row} (hl : l < h) (hi : ps.all (allowed l h) = true)
    (j : ℕ) (hp : passed ps l h j = true) {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) :
    let x := radius l h (Cell.unit.atVal p)
    0 ≤ res ps x (angle h x ((Cell.mk j 2).atVal q)) := by
  let t : Point := (p,q,0)
  have ht : pointOK t := ⟨hp0,hq0,le_rfl⟩
  have hx := rep_rad ht l h
  have hz := rep_base (t:=t)
  obtain ⟨hw,hv⟩ := rep_angle ht h j hx hz
  obtain ⟨h₁,h₂⟩ := radius_mem hl (at_unit ht.1)
  have hc := rep_combine hi h₁ h₂ hx hz
  have hu := (rep_finish hx hz hv hw hc).nonneg ht hp
  have hd := Dp
  have hn : 0 < 1+t.1 := by linarith [ht.1]
  have hm : 0 < 1+t.2.1 := by linarith [ht.2.1]
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hu (by positivity)) (by positivity)

end LJ.Stability.Bond.Refined.Cert
