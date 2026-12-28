import LJ.Sign
import LJ.Laplace

/-! Positive kernels obtained by integrating sinc against t exp(-t) p(t). -/
noncomputable section
namespace LJ.IP
open MeasureTheory Set Finset Laplace

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, Nat.factorial_succ, ih]

def fn (p : Poly) (n : ℕ) (r t : ℝ) := radialTerm n r t * ev p t

theorem fn_cons (a : ℤ) (p : Poly) (n : ℕ) (r : ℝ) :
    fn (a::p) n r = fun t => a * radialTerm n r t + fn p (n+1) r t := by
  funext t
  simp only [fn,ev,radialTerm,pow_succ]
  ring

theorem fn_int (p : Poly) (n : ℕ) (r : ℝ) :
    Integrable (fn p n r) (volume.restrict (Ioi 0)) := by
  induction p generalizing n with
  | nil =>
    have e : fn [] n r = 0 := by funext t; simp [fn,ev]
    rw [e]; exact integrable_zero _ _ _
  | cons a p ih =>
    rw [fn_cons]
    exact ((radial_int n r).const_mul _).add (ih _)

def K (p : Poly) (n : ℕ) (r : ℝ) := ∫ t in Ioi (0:ℝ), fn p n r t

@[simp] theorem K_nil (n : ℕ) (r : ℝ) : K [] n r = 0 := by simp [K,fn,ev]

theorem K_cons (a : ℤ) (p : Poly) (n : ℕ) (r : ℝ) :
    K (a::p) n r = a * (∫ t in Ioi (0:ℝ), radialTerm n r t) + K p (n+1) r := by
  unfold K
  rw [fn_cons, integral_add ((radial_int n r).const_mul _) (fn_int _ _ _),integral_const_mul]

theorem K_zero (p : Poly) (n : ℕ) : K p n 0 = (atZero p n:ℝ) := by
  induction p generalizing n with
  | nil => simp [atZero]
  | cons a p ih =>
    rw [K_cons, ih, atZero, fact_eq]
    simp [radialTerm,real_moment]

def transform : Poly → ℕ → ℝ → ℂ
  | [], _, _ => 0
  | a::p, n, r => (a*(fact n:ℂ) + transform p (n+1) r)/den r

theorem K_transform (p : Poly) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    K p n r = (transform p n r / den r ^ n).im / r := by
  induction p generalizing n with
  | nil => simp [transform]
  | cons a p ih =>
    rw [K_cons,ih,radial_moment _ hr,transform, fact_eq, div_div,← pow_succ',add_div,
      mul_div_assoc, Complex.add_im,Complex.mul_im]
    simp
    ring

theorem K_posSum {p : Poly} (hp : ∀ t, 0 ≤ t → 0 ≤ ev p t) (s : ℝ) :
    NonnegSum (fun r => K p 0 (r/s)) := by
  intro ι A x
  unfold K
  rw [integral_double A (fun i j => fn p 0 (‖x i - x j‖/s)) (fun i j => fn_int _ _ _)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := le_of_lt ht
  have e (r : ℝ) : fn p 0 (r/s) t =
      (t * Real.exp (-t) * ev p t) * sinc (t/s*r) := by
    rw [fn,radialTerm,show r/s*t = t/s*r by ring]
    ring
  simp only [e, ← mul_sum]
  exact mul_nonneg (mul_nonneg (mul_nonneg ht' (Real.exp_pos _).le) (hp t ht'))
    (sinc_nonnegSum _ A x)

end LJ.IP
end
