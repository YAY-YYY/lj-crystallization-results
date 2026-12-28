import LJ.FineMetric

/-! Interval enclosure at one site for each of the four refined HCP moments. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


namespace Code

def aim (j k : ℕ) (s : Site) := if j=3 then late k B s else weight j k B s
def high (j : ℕ) : Bool := decide (j=3)

theorem piece3 (k u v : ℕ) :
    (piece 3 k false u v:ℝ) ≤ start 3 k u v*modifier k u v*exp (-(T*rate u v)) ∧
    start 3 k u v*modifier k u v*exp (-(T*rate u v)) ≤ (piece 3 k true u v:ℝ)+1 := by
  simp only [piece,if_true]
  have a (hi : Bool) := Exact.floor_bound
    (G*C^(3+k)*v^k*numerator k (radius u v)*power hi hu 18 u*power hi hv 14 v)
    (radius u v^(3+k)*den*Z^2)
  simp_rw [normalize] at a
  have h := mul_nonneg (start_pos 3 k u v) (mod_pos k u v)
  exact ⟨(a false).1.trans (mul_le_mul_of_nonneg_left (expFactor_eq u v).1 h),
    (mul_le_mul_of_nonneg_left (expFactor_eq u v).2 h).trans (a true).2⟩

theorem piece_ok (j k u v : ℕ) (s : Site) (a : (u:ℝ) = 36*horiz s)
    (f : (v:ℝ) = vert s) :
    (piece j k false u v:ℝ) ≤ G*aim j k s ∧
    G*aim j k s ≤ (piece j k (high j) u v:ℝ)+1 := by
  have r : rate u v = q B s := by rw [rate,a,f,q];ring
  have h : start j k u v = G*weight j k B s := by rw [start_eq,f,r,weight]
  by_cases t : j = 3
  · subst j
    have b := piece3 k u v
    rw [h,modifier_eq,r] at b
    simp only [aim,if_true,late,high,decide_true]
    constructor <;> linarith only [b.1,b.2]
  simp only [piece,high,t,decide_false,if_false,aim,← h]
  unfold start
  simpa only [Nat.cast_pow] using Exact.floor_bound (G*C^(j+k)*v^k) (radius u v^(j+k))

end Code

end LJ.Ewald
end
