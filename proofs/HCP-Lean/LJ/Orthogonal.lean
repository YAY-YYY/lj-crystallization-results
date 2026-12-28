import LJ.ThetaFine
import LJ.Moments

/-! Four rectangular sublattices and the exact product formula for the full two-site HCP heat trace. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open Theta

abbrev Label := Bool × Bool

def tensor : Label × Z3 ≃ Site where
  toFun r := (r.1.1,r.2.1-r.2.2.1,2*r.2.2.1+r.1.2.toNat,r.2.2.2)
  invFun s := ((s.1,decide (s.2.2.1%2=1)),s.2.1+s.2.2.1/2,s.2.2.1/2,s.2.2.2)
  left_inv := by
    rintro ⟨⟨e,_|_⟩,i,j,k⟩ <;> simp
    all_goals omega
  right_inv := by
    rintro ⟨b,i,j,k⟩
    by_cases t : j%2=1 <;> simp [t]
    all_goals omega

def r₁ (l : Label) := ((l.1.toNat:ℝ)+l.2.toNat)/2
def r₂ (l : Label) := (l.1.toNat:ℝ)/6+l.2.toNat/2
def r₃ (l : Label) := (l.1.toNat:ℝ)/2

def heat (b t : ℝ) (s : Site) := exp (-(q b s*t))
def piece (b t : ℝ) (l : Label) := row t (r₁ l) * (row (3*t) (r₂ l)*row (4*b*t) (r₃ l))
def trace (b t : ℝ) := ∑' s, heat b t s

theorem identity (b t : ℝ) (l : Label) (n : Z3) :
    heat b t (tensor (l,n)) = bump t (r₁ l) n.1 *
      (bump (3*t) (r₂ l) n.2.1 * bump (4*b*t) (r₃ l) n.2.2) := by
  rw [heat,bump,bump,bump,← exp_add,← exp_add]
  congr 1
  have f : flag (tensor (l,n)) = (l.1.toNat:ℝ) := by
    rcases l with ⟨_|_,d⟩ <;> simp [tensor,flag]
  simp only [q,horiz,rowX,rowY,vert,layer,f,r₁,r₂,r₃]
  simp [tensor]
  ring

variable {b t : ℝ}

theorem heat_piece (a : 0 < b) (p : 0 < t) (l : Label) :
    HasSum (fun n => heat b t (tensor (l,n))) (piece b t l) := by
  have h := bump_sum p (r₁ l)
  have i := bump_sum (by positivity : 0 < 3*t) (r₂ l)
  have j := bump_sum (by positivity : 0 < 4*b*t) (r₃ l)
  have d := i.mul_of_nonneg j (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  have e := h.mul_of_nonneg d (fun _ => (exp_pos _).le)
    (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
  exact (h.hasSum.mul (i.hasSum.mul j.hasSum d) e).congr_fun (identity _ _ l)

theorem heat_prod (a : 0 < b) (p : 0 < t) :
    Summable (heat b t ∘ tensor) := by
  apply (summable_prod_of_nonneg (f := heat b t ∘ tensor) (fun _ => (exp_pos _).le)).mpr
  exact ⟨fun l => (heat_piece a p l).summable,(hasSum_fintype _).summable⟩

theorem heat_sum (a : 0 < b) (p : 0 < t) : Summable (heat b t) :=
  tensor.summable_iff.mp (heat_prod a p)

theorem trace_eq (a : 0 < b) (p : 0 < t) : trace b t = ∑ l, piece b t l := by
  rw [trace,← tensor.tsum_eq]
  change ∑' r, (heat b t ∘ tensor) r = _
  rw [(heat_prod a p).tsum_prod,tsum_fintype]
  exact Finset.sum_congr rfl fun l _ => (heat_piece a p l).tsum_eq

end LJ.Ewald
end
