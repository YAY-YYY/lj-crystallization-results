import LJ.Tight.Atom

/-! Explicit integer tests implying the local energy/force budget. -/
namespace LJ.Stability.Bond.Refined.Cert
open Finset
open scoped Classical RealInnerProductSpace


def hit (p : Row) : ℤ :=
  let U := max 0 (A^2-(p.R-D)^2)
  let W := max 0 (C^2-(p.R-D)^2)
  let M := 24*D^2*p.R^2*(U^2+2*C^2*W-W^2)
  let N := 4*D*p.R*(U^3+3*C^2*W^2-W^3)
  let L := U^4+4*C^2*W^3-W^4
  4*p.u*M + 4*p.v*(M-N) + p.w*2*(2*M-6*N+3*L)

def hits (ps : List Row) : ℤ := (ps.map hit).sum

def costOK (ps : List Row) : Bool :=
  decide (10*(prices ps * D^3 - hits ps) ≤ 7827*T*D^3)

theorem hit_eq (p : Row) : (hit p:ℝ) = atom p D 1 := by
  simp only [hit,atom,m0,m1,m2,H,term,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
    Int.cast_max,Int.cast_zero,Int.cast_ofNat]
  norm_num

theorem hits_eq (ps : List Row) : (hits ps:ℝ) = total ps D 1 := by
  induction ps with
  | nil => simp [hits,total]
  | cons p ps ih =>
    rw [hits,List.map_cons,List.sum_cons,Int.cast_add,hit_eq]
    exact congrArg (atom p D 1 + ·) ih

theorem cost {ps : List Row} (h : costOK ps = true) :
    (prices ps:ℝ) - total ps D 1 / (D:ℝ)^3 ≤ T*782.7 := by
  rw [costOK,decide_eq_true_eq] at h
  have he : (10:ℝ)*(prices ps * (D:ℝ)^3 - hits ps) ≤ 7827*T*(D:ℝ)^3 := by exact_mod_cast h
  rw [hits_eq] at he
  rw [sub_le_comm,le_div_iff₀ (pow_pos Dp 3)]
  linarith only [he]

noncomputable def res (ps : List Row) (x s : ℝ) :=
  x^10 * total ps x s - 12*T*s*((S:ℝ)^7*x^6-(S:ℝ)^13) +
  G*((S:ℝ)^12*x-2*(S:ℝ)^6*x^7)

def Covers (ps : List Row) : Prop :=
  ∀ x s : ℝ, D ≤ x → x ≤ O → -1 ≤ s → s ≤ 1 → 2*D*s ≤ x → 0 ≤ res ps x s

theorem res_eq (ps : List Row) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    res ps (S*r) s = (S*r)^13 *
      (total ps (S*r) s / (S*r)^3 - T*demand 1 r s) := by
  have hp := Sp
  rw [res,geq,demand]
  field_simp
  ring

theorem res_ge {ps : List Row} (h : Covers ps) {r s : ℝ}
    (hr : d ≤ r) (ho : r ≤ 7) (hs : |s| ≤ 1) (he : 2*d*s ≤ r) :
    T*demand 1 r s ≤ total ps (S*r) s / (S*r)^3 := by
  have hp := d_pos.trans_le hr
  have hu := h (S*r) s (by rw [deq];exact mul_le_mul_of_nonneg_left hr Sp.le)
    (by rw [oeq];exact mul_le_mul_of_nonneg_left ho Sp.le) (abs_le.mp hs).1 (abs_le.mp hs).2
    (by rw [deq];linarith only [mul_le_mul_of_nonneg_left he Sp.le])
  rw [res_eq ps hp] at hu
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hu (pow_pos (mul_pos Sp hp) _))

end LJ.Stability.Bond.Refined.Cert
