import LJ.Dilate
import LJ.Charge
import LJ.Uni

/-! A scaled radial Laplace kernel and the residual polynomials after the
Gram contribution is included. All auxiliary cached polynomials are verified. -/
namespace LJ.Tri
open LJ.IP LJ.Stability

structure Axis where
  p : Poly
  den : Poly
  rem : Poly
  a : ℤ
  b : ℤ
  H : ℤ
  L : ℤ
  s : ℕ
  sigmaNum : ℕ
  sigmaDen : ℕ

namespace Axis
variable (W : Axis)
def S := W.s^2
noncomputable def sigma : ℝ := (W.sigmaNum:ℝ)/W.sigmaDen
noncomputable def scale : ℝ := (W.s:ℝ)/1000

structure Ready : Prop where
  pos : 0 < W.s
  sd : 0 < W.sigmaDen
  ratio : W.sigmaDen ≤ W.sigmaNum
  hH : 0 < W.H
  hL : 0 < W.L
  ha : W.a * ((W.s:ℤ)*W.sigmaDen)^12 = W.L * (1000*(W.sigmaNum:ℤ))^12
  hb : W.b * ((W.s:ℤ)*W.sigmaDen)^6 = 2 * W.L * (1000*(W.sigmaNum:ℤ))^6
  hden : W.den = (lap W.p 0).2.2
  hrem : W.rem = residual W.p W.a W.b 0

def payment (A : Data) (i : ℕ) :=
  plus (times ((A.grid.band i).delta^2) W.rem)
    (triple (triple (times (-W.H) (A.charge i W.S W.den))))

def CellOK (A : Data) (i : ℕ) : Prop :=
  ∀ x : ℝ, ((A.grid.band i).a:ℝ)^2 / W.S ≤ x →
    x ≤ ((A.grid.band i).b:ℝ)^2 / W.S → 0 ≤ ev (W.payment A i) x

def TailOK (A : Data) : Prop :=
  ∀ x : ℝ, (A.grid.node A.grid.size:ℝ)^2 / W.S ≤ x → 0 ≤ ev W.rem x

variable {W} {A : Data}

theorem Ready.scale_pos (h : W.Ready) : 0 < W.scale :=
  div_pos (Nat.cast_pos.mpr h.pos) (by norm_num)

theorem Ready.S_pos (h : W.Ready) : 0 < W.S := pow_pos h.pos _

theorem Ready.milli (h : W.Ready) (r : ℝ) : W.S * (r/W.scale)^2 = radius r ^ 2 := by
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr h.pos
  unfold S scale radius
  push_cast; field_simp; ring

theorem Ready.sigma_ge (h : W.Ready) : 1 ≤ W.sigma := by
  rw [sigma,le_div_iff₀ (Nat.cast_pos.mpr h.sd),one_mul]
  exact_mod_cast h.ratio

theorem Ready.scales (h : W.Ready) :
    W.a * W.scale^12 = (W.L:ℝ)*W.sigma^12 ∧ W.b * W.scale^6 = 2*(W.L:ℝ)*W.sigma^6 := by
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr h.sd
  unfold scale sigma
  simp only [div_pow,← mul_div_assoc]
  constructor
  · have he := congrArg (Int.cast (R:=ℝ)) h.ha
    push_cast at he
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination he
  · have he := congrArg (Int.cast (R:=ℝ)) h.hb
    push_cast at he
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination he

theorem Ready.energy_eq (h : W.Ready) {r : ℝ} (hr : 0 < r) :
    (W.a:ℝ) - W.b*((r/W.scale)^2)^3 =
    ((r/W.scale)^2)^6 * (W.L * V (r/W.sigma)) := by
  obtain ⟨ha,hb⟩ := h.scales
  have hs := h.scale_pos
  have hq := zero_lt_one.trans_le h.sigma_ge
  unfold V
  field_simp
  linear_combination W.scale^6*r^18*ha - W.scale^6*r^24*hb

theorem Ready.positive (h : W.Ready) (r : ℝ) : 0 < ev W.den (r^2) := by
  rw [h.hden]
  exact lap_pos W.p 0 r

theorem Ready.identity (h : W.Ready) {r : ℝ} (hr : 0 < r) :
    ev W.rem ((r/W.scale)^2) =
    (W.L*V (r/W.sigma) - K W.p 0 (r/W.scale)) * (((r/W.scale)^2)^6 * ev W.den ((r/W.scale)^2)) := by
  have hp := div_pos hr h.scale_pos
  rw [h.hrem,h.hden,residual_ev,← K_rat W.p hp.ne',h.energy_eq hr]
  push_cast; ring

theorem Ready.live (h : W.Ready) {r : ℝ} (hr : 0 < r) (ha : A.grid.Active r)
    (hc : W.CellOK A (A.grid.seek r)) :
    K W.p 0 (r/W.scale) + W.H*A.star.fee r ≤ W.L*V (r/W.sigma) := by
  let x := (r/W.scale)^2
  let i := A.grid.seek r
  let w := A.grid.band i
  have hs : (0:ℝ) < W.S := Nat.cast_pos.mpr h.S_pos
  have hu := radius_nonneg hr.le
  have hl : (w.a:ℝ)^2 ≤ radius r ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) ha.limits.1 2
  have hh : radius r ^ 2 < (w.b:ℝ)^2 := pow_lt_pow_left₀ ha.limits.2 hu (by decide : 2 ≠ 0)
  have hms : W.S * x = radius r ^ 2 := h.milli r
  have hcheck := hc x
    ((div_le_iff₀' hs).mpr (hl.trans_eq hms.symm))
    ((le_div_iff₀' hs).mpr (hms.trans_le hh.le))
  rw [payment,ev_plus,ev_times,ev_triple,ev_triple,ev_times,
    A.charge_ev i W.S W.den x (radius r ^ 2) hl hh hms,
    ← show A.star.fee r = A.diagAt i (w.localCoord (radius r ^ 2)) (radius r ^ 2) +
        2*A.pairAt i (w.localCoord (radius r ^ 2)) from Data.fee_eq ha] at hcheck
  push_cast at hcheck
  have hd := (Band.scale hl hh).1
  have hx : 0 < x := pow_pos (div_pos hr h.scale_pos) _
  have hdp : 0 < ev W.den x := h.positive _
  have hrem : ev W.rem x = (W.L*V (r/W.sigma) - K W.p 0 (r/W.scale)) * (x^6 * ev W.den x) :=
    h.identity hr
  rw [hrem] at hcheck
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < (w.delta:ℝ)^2 * (x^6 * ev W.den x) by positivity)
  refine hcheck.trans_eq ?_
  unfold w i
  ring

theorem Ready.tail (h : W.Ready) {r : ℝ} (hr : 0 < r)
    (ha : A.grid.node A.grid.size ≤ radius r) (hc : W.TailOK A) :
    K W.p 0 (r/W.scale) + W.H*A.star.fee r ≤ W.L*V (r/W.sigma) := by
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr h.S_pos
  have hh := hc ((r/W.scale)^2) ((div_le_iff₀' hs).mpr
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2).trans_eq (h.milli r).symm))
  have hna : ¬ A.grid.Active r := fun hh => not_lt_of_ge ha hh.2
  rw [Data.fee_zero hna,mul_zero,add_zero]
  rw [h.identity hr] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh
    (mul_pos (pow_pos (pow_pos (div_pos hr h.scale_pos) _) _) (h.positive _)))

theorem Ready.bound (h : W.Ready) (h0 : 0 < A.start)
    (hc : ∀ i, i < A.grid.size → W.CellOK A i) (hf : W.TailOK A)
    (r : ℝ) (hr : A.start ≤ r) :
    K W.p 0 (r/W.scale) + W.H*A.star.fee r ≤ W.L*V (r/W.sigma) := by
  rcases lt_or_ge (radius r) (A.grid.node A.grid.size:ℝ) with hlt|hge
  · have ha : A.grid.Active r := ⟨by unfold Data.start at hr; unfold radius; linarith,hlt⟩
    exact h.live (h0.trans_le hr) ha (hc _ ha.lt_size)
  · exact h.tail (h0.trans_le hr) hge hf

end Axis
end LJ.Tri
