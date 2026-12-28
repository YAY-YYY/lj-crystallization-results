import LJ.Bases
import LJ.Enclosure

/-! Real interpretation of the squared distance, polynomial and two directed exponential factors. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


namespace Code

def rate (u v : ℕ) := (u:ℝ)/36+B*v
def start (j k u v : ℕ) := ((G*C^(j+k)*v^k:ℕ):ℝ) / ((radius u v:ℝ)^(j+k))
def modifier (k u v : ℕ) := (numerator k (radius u v):ℝ)/den
def expFactor (hi : Bool) (u v : ℕ) :=
  (power hi hu 18 u:ℝ)*(power hi hv 14 v:ℝ) / (Z:ℝ)^2

theorem radius_eq (u v : ℕ) : (radius u v:ℝ) = C * rate u v := by
  norm_num [radius,rate,C,D,B,P]
  ring

theorem start_eq (j k u v : ℕ) : start j k u v = G*((v:ℝ)^k/rate u v^(j+k)) := by
  rw [start,radius_eq,mul_pow]
  push_cast
  rw [mul_comm (G:ℝ),mul_assoc,mul_div_mul_left _ _ (pow_pos C_pos _).ne']
  ring

theorem modifier_eq (k u v : ℕ) : modifier k u v = poly k (T*rate u v) := by
  simp only [modifier,numerator,den,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    radius_eq,poly,T]
  have e := C_pos
  field_simp
  ring

theorem expFactor_eq (u v : ℕ) :
    expFactor false u v ≤ exp (-(T*rate u v)) ∧ exp (-(T*rate u v)) ≤ expFactor true u v := by
  have e : -(T*rate u v) = (u:ℝ)*(-1/576)+(v:ℝ)*(-(B/16)) := by unfold T rate;ring
  have l := hu_power false u
  have L := hv_power false v
  have r := hu_power true u
  have R := hv_power true v
  simp only [relates,Bool.false_eq_true,if_false,if_true] at l L r R
  have p := Z_pos
  rw [e,exp_add,expFactor,expFactor,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor
  · linarith only [mul_le_mul l L (by positivity) (by positivity)]
  linarith only [mul_le_mul r R (by positivity) (by positivity)]

theorem start_pos (j k u v : ℕ) : 0 ≤ start j k u v := by unfold start; positivity
theorem mod_pos (k u v : ℕ) : 0 ≤ modifier k u v := by unfold modifier; positivity

theorem normalize (k u v : ℕ) (hi : Bool) :
    ((G*C^(3+k)*v^k*numerator k (radius u v)*power hi hu 18 u*power hi hv 14 v:ℕ):ℝ) /
      ((radius u v^(3+k)*den*Z^2:ℕ):ℝ) = start 3 k u v*modifier k u v * expFactor hi u v := by
  unfold start modifier expFactor
  rw [div_mul_div_comm,div_mul_div_comm]
  push_cast
  ring

end Code

end LJ.Ewald
end
