import LJ.Edge.CircleValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Orthogonal coordinates and a common observation circle for all third points. -/
noncomputable section
namespace LJ.Edge

open MeasureTheory Finset LJ.Stability
open LJ.Stability.Bond (d d_pos)
open scoped Classical Real RealInnerProductSpace

open LJ.Angular (axis inner_axis)

theorem coord_sq (p : E) : ‖p‖^2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]

def place (a b r θ : ℝ) : E :=
  (a*r) • axis 0 + (b*Real.cos θ) • axis 1 + (b*Real.sin θ) • axis 2

theorem place_cont (a b r : ℝ) : Continuous (place a b r) := by
  unfold place
  fun_prop

theorem axis_distance (r : ℝ) (p : E) :
    ‖r • axis 0-p‖^2 = (r-p 0)^2 + p 1^2 + p 2^2 := by
  rw [coord_sq]
  norm_num [axis,EuclideanSpace.single_apply,PiLp.sub_apply,PiLp.smul_apply,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]

theorem place_sq (a b r θ : ℝ) (p : E) :
    ‖p-place a b r θ‖^2 =
    (1-a)*‖p‖^2 + a*‖r • axis 0-p‖^2 - a*(1-a)*r^2 + b^2 -
    2*b*(p 1*Real.cos θ + p 2*Real.sin θ) := by
  rw [coord_sq,coord_sq p,axis_distance]
  norm_num [place,axis,EuclideanSpace.single_apply,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
  linear_combination b^2 * Real.cos_sq_add_sin_sq θ

theorem first_endpoint_sq (a b r θ : ℝ) :
    ‖(0:E)-place a b r θ‖^2 = a^2*r^2+b^2 := by
  rw [place_sq,axis_distance]
  simp
  ring

theorem second_endpoint_sq (a b r θ : ℝ) :
    ‖r • axis 0-place a b r θ‖^2 = (1-a)^2*r^2+b^2 := by
  rw [place_sq,sub_self,coord_sq]
  norm_num [axis,EuclideanSpace.single_apply,PiLp.smul_apply,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
  ring

def normalPart (p : E) : ℂ := ⟨p 1,p 2⟩

theorem normal_amplitude {r : ℝ} (hr : 0 < r) (p : E) :
    rho r ‖p‖ ‖r • axis 0 - p‖ = ‖normalPart p‖ := by
  have hp : r^2+‖p‖^2-‖r • axis 0 - p‖^2 = 2*r*p 0 := by
    rw [coord_sq p,axis_distance]
    ring
  rw [rho,hp,Complex.norm_def,Complex.normSq_apply]
  apply congrArg Real.sqrt
  rw [coord_sq]
  unfold normalPart
  dsimp only
  field_simp
  ring

theorem normal_phase (p : E) (θ : ℝ) :
    p 1*Real.cos θ + p 2*Real.sin θ =
    ‖normalPart p‖ * Real.cos (θ-(normalPart p).arg) := by
  rw [Real.cos_sub,mul_add,mul_left_comm ‖normalPart p‖ (Real.cos θ),
    mul_left_comm ‖normalPart p‖ (Real.sin θ),Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  unfold normalPart
  dsimp only
  ring

def wt (q : ℝ) : ℝ := max 0 (1-2*q/d^2)

theorem plane_wave (a b : ℝ) {r : ℝ} (hr : 0 < r) (p : E) (θ : ℝ) :
    wt (‖p-place a b r θ‖^2) =
    wave (h a b r ‖p‖ ‖r • axis 0-p‖) (k b r ‖p‖ ‖r • axis 0-p‖)
      (θ-(normalPart p).arg) := by
  rw [place_sq,normal_phase,wt,wave,h,k,normal_amplitude hr]
  congr 1
  ring

/-- A reflection with the prescribed displacement as first coordinate axis. -/
def upright (x y : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.span ℝ {y-x-‖x-y‖ • axis 0})ᗮ.reflection

theorem upright_edge (x y : E) : upright x y (y-x) = ‖x-y‖ • axis 0 := by
  apply Submodule.reflection_sub
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),norm_sub_rev y x]
  simp [axis]

def localPoint (x y z : E) := upright x y (z-x)

def observer (a b : ℝ) (x y : E) (θ : ℝ) :=
  x + (upright x y).symm (place a b ‖x-y‖ θ)

theorem observation_sq (a b : ℝ) (x y z : E) (θ : ℝ) :
    ‖z-observer a b x y θ‖^2 = ‖localPoint x y z - place a b ‖x-y‖ θ‖^2 := by
  rw [observer,sub_add_eq_sub_sub,← (upright x y).norm_map (z-x-_),
    LinearIsometryEquiv.map_sub,LinearIsometryEquiv.apply_symm_apply]
  rfl

def signal (a b : ℝ) (x y z : E) (θ : ℝ) := wt (‖z-observer a b x y θ‖^2)

theorem signal_cont (a b : ℝ) (x y z : E) : Continuous (signal a b x y z) := by
  unfold signal wt observer
  have hp := place_cont a b ‖x-y‖
  fun_prop

theorem signal_start (a b : ℝ) (x y : E) (θ : ℝ) :
    signal a b x y x θ = endpoint a b ‖x-y‖ := by
  rw [signal,observation_sq,localPoint,sub_self,map_zero,first_endpoint_sq]
  rfl

theorem signal_finish (a b : ℝ) (x y : E) (θ : ℝ) :
    signal a b x y y θ = endpoint (1-a) b ‖x-y‖ := by
  rw [signal,observation_sq,localPoint,upright_edge,second_endpoint_sq]
  rfl

theorem signal_mean (a b : ℝ) {x y : E} (hxy : x ≠ y) (z : E) :
    avg (signal a b x y z) = P a b ‖x-y‖ ‖x-z‖ ‖y-z‖ := by
  have hr := norm_sub_pos_iff.mpr hxy
  let p := localPoint x y z
  have hp : ‖p‖ = ‖x-z‖ := by
    rw [show p = upright x y (z-x) from rfl,LinearIsometryEquiv.norm_map,norm_sub_rev]
  have hw : ‖‖x-y‖ • axis 0 - p‖ = ‖y-z‖ := by
    rw [← upright_edge,show p = upright x y (z-x) from rfl,← LinearIsometryEquiv.map_sub,
      LinearIsometryEquiv.norm_map,sub_sub_sub_cancel_right]
  have he (θ : ℝ) : signal a b x y z θ =
      wave (h a b ‖x-y‖ ‖x-z‖ ‖y-z‖) (k b ‖x-y‖ ‖x-z‖ ‖y-z‖)
        (θ-(normalPart p).arg) := by
    rw [signal,observation_sq,plane_wave a b hr]
    change wave (h _ _ _ ‖p‖ _) (k _ _ ‖p‖ _) _ = _
    rw [hp,hw]
  rw [funext he,avg_shift]
  rfl

end LJ.Edge
end
