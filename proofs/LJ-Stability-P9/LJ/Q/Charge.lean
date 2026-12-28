import LJ.Q.Arm
import LJ.Charge

/-! On the diagonal, put x = (r/s)². Substitution of three weights
on each arm produces a polynomial of degree at most five in x. -/
namespace LJ.Tri.Data
open Finset LJ.Stability LJ.IP

variable (A : Data)

noncomputable def qDiagAt (i : ℕ) (s x : ℝ) :=
  let j := A.grid.size+1+i
  A.diagAt i s x + s*(1-s)*(A.weight j i x*(1-s)+A.weight j (i+1) x*s) +
    s*(1-s)*(A.weight i j x*(1-s)+A.weight (i+1) j x*s) +
    A.weight j j x*(s*(1-s))*(s*(1-s))

noncomputable def qPairAt (i : ℕ) (s : ℝ) :=
  A.gram 0 A.qRef i*(1-s) + A.gram 0 A.qRef (i+1)*s +
    A.gram 0 A.qRef (A.grid.size+1+i)*(s*(1-s))

variable {A} {a : ℝ}

theorem qDiag_eq (h : A.grid.Active a) :
    A.qStar.diag a = A.qDiagAt (A.grid.seek a) (A.grid.param a) (radius a ^ 2) := by
  rw [Star.diag,qDiagAt,diagAt,pow_two]
  change ∑ k ∈ range (A.L+1), A.qStar.dot k a a = _
  simp only [weight_eval,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [qDot_eval h h]
  simp only [qBox,Q.patch,Q.Patch.ev,Quad.ev,corners]
  ring

theorem qPair_eq (h : A.grid.Active a) :
    A.qStar.crossTerm a = A.qPairAt (A.grid.seek a) (A.grid.param a) := by
  simp only [Star.crossTerm,qStar,if_pos h,qPairAt,gram,cast_isum,
    Int.cast_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp [qMix,mix,alt]
  ring

theorem qFee_eq (h : A.grid.Active a) :
    A.qStar.fee a = A.qDiagAt (A.grid.seek a) (A.grid.param a) (radius a ^ 2) +
      2 * A.qPairAt (A.grid.seek a) (A.grid.param a) := by
  rw [Star.fee,qDiag_eq h,qPair_eq h]

variable (A)
def qCharge (i S : ℕ) (p : Poly) : Poly :=
  let w := A.grid.band i
  let j := A.grid.size+1+i
  let lo := fun v => times w.delta (w.low S v)
  let hi := fun v => times w.delta (w.high S v)
  let bump := fun v => w.low S (w.high S v)
  let u := lo p
  let v := hi p
  let z := bump p
  let dot := fun r => plus (plus (A.weightOp r i S u) (A.weightOp r (i+1) S v)) (A.weightOp r j S z)
  let diag := plus (plus (lo (dot i)) (hi (dot (i+1)))) (bump (dot j))
  let c := plus (plus (times (A.gram 0 A.qRef i) u) (times (A.gram 0 A.qRef (i+1)) v))
      (times (A.gram 0 A.qRef j) z)
  plus diag (times (2*w.delta^2) c)

set_option maxHeartbeats 800000 in
theorem qCharge_ev (i S : ℕ) (p : Poly) (x u : ℝ)
    (hl : ((A.grid.band i).a:ℝ)^2 ≤ u) (hu : u < ((A.grid.band i).b:ℝ)^2)
    (he : S*x = u) :
    ev (A.qCharge i S p) x = ((A.grid.band i).delta:ℝ)^4 *
      (A.qDiagAt i ((A.grid.band i).localCoord u) u +
        2*A.qPairAt i ((A.grid.band i).localCoord u)) * ev p x := by
  obtain ⟨_,h1,h2⟩ := Band.scale hl hu
  simp only [qCharge,ev_plus,low_ev,high_ev,ev_times,weightOp_ev,
    he,h1,h2,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,qDiagAt,diagAt,qPairAt]
  ring

end LJ.Tri.Data
