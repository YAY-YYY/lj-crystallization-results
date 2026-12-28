import LJ.Synthesis

/-! The radial charge of an active arm is cubic in its squared length. -/
namespace LJ.Tri.Data
open Finset LJ.Stability LJ.IP

variable (A : Data)
def evenG (i j : ℕ) : ℤ :=
  isum (fun k => if k%2=0 then A.gram k i j else 0) (A.L+1)
def oddG (i j : ℕ) : ℤ :=
  isum (fun k => if k%2=0 then 0 else A.gram k i j) (A.L+1)
noncomputable def weight (i j : ℕ) (x : ℝ) : ℝ := A.evenG i j + A.oddG i j*x

theorem weight_eval (i j : ℕ) (x : ℝ) :
    A.weight i j x = ∑ k ∈ range (A.L+1), (A.gram k i j:ℝ) * alt k x := by
  simp only [weight,evenG,oddG,cast_isum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold alt
  split <;> simp

noncomputable def diagAt (i : ℕ) (s x : ℝ) :=
  A.weight i i x*((1-s)*(1-s)) + A.weight i (i+1) x*((1-s)*s) +
  A.weight (i+1) i x*(s*(1-s)) + A.weight (i+1) (i+1) x*(s*s)

noncomputable def pairAt (i : ℕ) (s : ℝ) :=
  A.gram 0 A.refIndex i*(1-s) + A.gram 0 A.refIndex (i+1)*s

variable {A} {a : ℝ}

theorem diag_eq (h : A.grid.Active a) :
    A.star.diag a = A.diagAt (A.grid.seek a) (A.grid.param a) (radius a ^ 2) := by
  rw [Star.diag,diagAt,pow_two]
  change ∑ k ∈ range (A.L+1), A.star.dot k a a = _
  simp only [weight_eval,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [dot_eval h h]
  simp only [gramBox,Quad.ev,corners]
  ring

theorem pair_eq (h : A.grid.Active a) :
    A.star.crossTerm a = A.pairAt (A.grid.seek a) (A.grid.param a) := by
  simp only [Star.crossTerm,star,if_pos h,pairAt,gram,cast_isum,
    Int.cast_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp [mix,alt]
  ring

theorem fee_eq (h : A.grid.Active a) :
    A.star.fee a = A.diagAt (A.grid.seek a) (A.grid.param a) (radius a ^ 2) +
      2 * A.pairAt (A.grid.seek a) (A.grid.param a) := by
  rw [Star.fee,diag_eq h,pair_eq h]

end LJ.Tri.Data

namespace LJ.Tri
open LJ.IP

def Band.delta (w : Band) : ℤ := (w.b:ℤ)^2 - (w.a:ℤ)^2
def Band.low (w : Band) (S : ℕ) (p : Poly) := lin ((w.b:ℤ)^2) (-(S:ℤ)) p
def Band.high (w : Band) (S : ℕ) (p : Poly) := lin (-((w.a:ℤ)^2)) S p

theorem Band.scale {w : Band} {x : ℝ} (hl : (w.a:ℝ)^2 ≤ x) (hu : x < (w.b:ℝ)^2) :
    0 < (w.delta:ℝ) ∧
    (w.b:ℝ)^2 - x = (1-w.localCoord x)*w.delta ∧
    x - (w.a:ℝ)^2 = w.localCoord x * w.delta := by
  have h : 0 < (w.b:ℝ)^2-(w.a:ℝ)^2 := sub_pos.mpr (hl.trans_lt hu)
  unfold delta localCoord
  push_cast
  rw [sub_mul,one_mul,div_mul_cancel₀ _ h.ne']
  exact ⟨h,by ring,rfl⟩

namespace Data
variable (A : Data)
def weightOp (i j S : ℕ) (p : Poly) :=
  lin (A.evenG i j) (A.oddG i j * S) p

def charge (i S : ℕ) (p : Poly) : Poly :=
  let w := A.grid.band i
  let u := w.low S p
  let v := w.high S p
  let a := w.low S (plus (A.weightOp i i S u) (A.weightOp i (i+1) S v))
  let b := w.high S (plus (A.weightOp (i+1) i S u) (A.weightOp (i+1) (i+1) S v))
  let c := plus (times (A.gram 0 A.refIndex i) u) (times (A.gram 0 A.refIndex (i+1)) v)
  plus (plus a b) (times (2*w.delta) c)

theorem low_ev (w : Band) (S : ℕ) (p : Poly) (x : ℝ) :
    ev (w.low S p) x = ((w.b:ℝ)^2 - S*x) * ev p x := by
  simp [Band.low,sub_eq_add_neg]

theorem high_ev (w : Band) (S : ℕ) (p : Poly) (x : ℝ) :
    ev (w.high S p) x = (S*x - (w.a:ℝ)^2) * ev p x := by
  simp [Band.high,sub_eq_add_neg,add_comm]

theorem weightOp_ev (i j S : ℕ) (p : Poly) (x : ℝ) :
    ev (A.weightOp i j S p) x = A.weight i j (S*x) * ev p x := by
  simp [weightOp,weight,mul_assoc]

theorem charge_ev (i S : ℕ) (p : Poly) (x u : ℝ)
    (hl : ((A.grid.band i).a:ℝ)^2 ≤ u) (hu : u < ((A.grid.band i).b:ℝ)^2)
    (he : S*x = u) :
    ev (A.charge i S p) x = ((A.grid.band i).delta:ℝ)^2 *
      (A.diagAt i ((A.grid.band i).localCoord u) u +
        2*A.pairAt i ((A.grid.band i).localCoord u)) * ev p x := by
  obtain ⟨_,h1,h2⟩ := Band.scale hl hu
  simp only [charge,ev_plus,low_ev,high_ev,ev_times,weightOp_ev,
    he,h1,h2,Int.cast_mul,Int.cast_ofNat,diagAt,pairAt]
  ring

end Data
end LJ.Tri
