import LJ.Regions
import LJ.QuadCode

/-! Three close-packed reference coordinate systems and the ten exact deformation coefficients. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000

abbrev Dev := Ten ℝ

def κ (m : Kind) : ℝ := if m = .sq then 1 else 3
def c (m : Kind) : ℝ := if m = .sq then 1/2 else 1/3
def shift (m : Kind) (s : Site) :=
  if m = .sq then flag s/2 else (if m = .abc then layer s else flag s)/3

def i (m : Kind) (s : Site) := (s.2.1:ℝ)+shift m s
def j (m : Kind) (s : Site) := (s.2.2.1:ℝ)+shift m s
def x (m : Kind) (s : Site) := if m = .sq then i m s else i m s+j m s/2
def y (m : Kind) (s : Site) := if m = .sq then j m s else j m s/2
def ρ (m : Kind) (s : Site) := x m s^2 + κ m*y m s^2
def R (m : Kind) (s : Site) := ρ m s + (1-c m)*layer s^2
def Q (m : Kind) (X L : ℝ) (s : Site) :=
  X*ρ m s+(L-c m*X)*layer s^2

def D (m : Kind) (v : Dev) (s : Site) :=
  v.t*(ρ m s-c m*layer s^2)+v.l*layer s^2+
    v.f*(x m s^2-κ m*y m s^2)+2*κ m*v.g*x m s*y m s+
    2*layer s*(v.a*x m s+κ m*v.b*y m s)+
    2*flag s*(v.p*x m s+κ m*v.q*y m s)+2*flag s*layer s*v.r

def diff (m : Kind) (v : Dev) (s : Site) := D m v s+(flag s-layer s^2)*v.u

def hSq (m : Kind) (v : Dev) := v.f^2+κ m*v.g^2
def aSq (m : Kind) (v : Dev) := v.a^2+κ m*v.b^2
def pSq (m : Kind) (v : Dev) := v.p^2+κ m*v.q^2

/-- The exact sum of the twelve nearest-neighbour squared errors. -/
def N (m : Kind) (v : Dev) :=
  if m = .sq then
    4*v.t^2+8*v.l^2+4*v.f^2+2*v.g^2+8*(aSq m v+pSq m v)+32*v.r^2
  else
    6*v.t^2+6*v.l^2+10/3*hSq m v+4*(aSq m v+pSq m v)+24*v.r^2+
      4*(if m = .abc then v.f*v.b+v.g*v.a else v.f*v.q+v.g*v.p)

def reciprocal (m : Kind) (s : Site) := 1/R m s^3

structure Range (m : Kind) (X L : ℝ) : Prop where
  xl : 941/1000 ≤ X
  xh : X ≤ 945/1000
  ll : 941/1000 ≤ L
  lh : L ≤ 945/1000
  vz : 94/100*(1-c m) ≤ L-c m*X
  lx : |X-943/1000| ≤ 13/10000
  lo : |L-943/1000| ≤ 13/10000

theorem κ_pos (m : Kind) : 0 < κ m := by cases m <;> simp [κ]
theorem c_range (m : Kind) : 1/3 ≤ c m ∧ c m ≤ 1/2 := by cases m <;> simp [c] <;> norm_num
theorem rho_pos (m : Kind) (s : Site) : 0 ≤ ρ m s :=
  add_nonneg (sq_nonneg _) (mul_nonneg (κ_pos m).le (sq_nonneg _))

theorem R_pos (m : Kind) (s : Site) : 0 ≤ R m s :=
  add_nonneg (rho_pos m s) (mul_nonneg (by linarith [c_range m]) (sq_nonneg _))

theorem vert_le (m : Kind) (s : Site) : layer s^2 ≤ 2*R m s := by
  unfold R
  linarith only [rho_pos m s,mul_le_mul_of_nonneg_right (c_range m).2 (sq_nonneg (layer s))]

theorem Q_lower {m : Kind} {X L : ℝ} (a : Range m X L) (s : Site) :
    94/100*R m s ≤ Q m X L s := by
  rw [R,Q]
  linarith only [mul_le_mul_of_nonneg_right (show 94/100 ≤ X by linarith [a.xl]) (rho_pos m s),
    mul_le_mul_of_nonneg_right a.vz (sq_nonneg (layer s))]

theorem R_aba (s : Site) : R .aba s = LJ.q (2/3) s := by
  simp [R,c,ρ,x,y,κ,i,j,shift,LJ.q,horiz,vert,rowX,rowY]
  ring

theorem R_sq (s : Site) : R .sq s = FCC.R s := by
  simp [R,c,ρ,x,y,κ,i,j,shift,FCC.R]
  ring

theorem Q_aba (X b : ℝ) (s : Site) :
    Q .aba X (X*(1/3+b)) s = X*LJ.q b s := by
  simp [Q,c,ρ,x,y,κ,i,j,shift,LJ.q,horiz,vert,rowX,rowY]
  ring

theorem Q_eq (m : Kind) (X : ℝ) (s : Site) : Q m X X s = X*R m s := by
  unfold Q R
  ring

theorem flag_sq (s : Site) : flag s^2 = flag s := by unfold flag; split <;> norm_num
theorem flag_le (s : Site) : flag s ≤ layer s^2 := by
  rcases s with ⟨b,i,j,k⟩
  cases b
  · simpa [layer,flag] using sq_nonneg (2*(k:ℝ))
  · change (1:ℝ) ≤ (2*(k:ℝ)+1)^2
    rcases le_or_gt 0 k with h|h
    · have e : 0 ≤ (k:ℝ) := by exact_mod_cast h
      nlinarith
    · have e : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith

end LJ.Rigid
end
