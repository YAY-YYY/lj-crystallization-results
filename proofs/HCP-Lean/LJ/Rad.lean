import LJ.Rigid

/-! Checking the integer metric and the rank-one quadratic contribution of each lattice site. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000

def bit (s : Site) : ℤ := s.1.toNat
def rad36 (m : Kind) (s : Site) := Code.rad m (bit s) s.2.1 s.2.2.1 s.2.2.2
def row36 (m : Kind) (s : Site) := Code.row m (bit s) s.2.1 s.2.2.1 s.2.2.2

def dot (a b : Dev) := a.t*b.t+a.l*b.l+a.f*b.f+a.g*b.g+a.a*b.a+a.b*b.b+a.p*b.p+a.q*b.q+a.r*b.r+a.u*b.u

def applyRow (a : Code.Row) (v : Dev) := dot (a.map (fun i : ℤ => (i:ℝ))) v

theorem bit_eq (s : Site) : (bit s:ℝ) = flag s := by
  rcases s with ⟨b,u⟩; cases b <;> simp [bit,flag]

theorem n_eq (s : Site) : (Code.n (bit s) s.2.2.2:ℝ) = layer s := by
  rw [Code.n,layer,Int.cast_add,Int.cast_mul,Int.cast_ofNat,bit_eq]

theorem x_eq (m : Kind) (s : Site) :
    (Code.x m (bit s) s.2.1 s.2.2.1 s.2.2.2:ℝ) = 6*x m s := by
  cases m <;> simp [Code.x,Code.phase,n_eq,x,i,j,shift,bit_eq] <;> ring

theorem y_eq (m : Kind) (s : Site) : (Code.y m (bit s) s.2.2.1 s.2.2.2:ℝ) = 6*y m s := by
  cases m <;> simp [Code.y,Code.phase,n_eq,y,j,shift,bit_eq] <;> ring

theorem κ_eq (m : Kind) : (Code.κ m:ℝ) = κ m := by
  cases m <;> simp [κ,Code.κ]

theorem ρ_eq (m : Kind) (s : Site) :
    (Code.rho m (bit s) s.2.1 s.2.2.1 s.2.2.2:ℝ) = 36*ρ m s := by
  unfold Code.rho ρ
  push_cast
  rw [x_eq,κ_eq,y_eq];ring

theorem cn_eq (m : Kind) (s : Site) :
    (Code.cn m (bit s) s.2.2.2:ℝ) = 36*c m*layer s^2 := by
  cases m <;> simp [Code.cn,n_eq,c] <;> norm_num

theorem rad_eq (m : Kind) (s : Site) : (rad36 m s:ℝ) = 36*R m s := by
  have e : ((Code.rho m (bit s) s.2.1 s.2.2.1 s.2.2.2+36*(Code.n (bit s) s.2.2.2)^2-
      Code.cn m (bit s) s.2.2.2:ℤ):ℝ) = 36*R m s := by
    push_cast
    rw [ρ_eq,n_eq,cn_eq,R]
    ring
  rw [rad36,Code.rad,← Int.cast_natCast,Int.toNat_of_nonneg]
  · exact e
  · exact_mod_cast (le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 36) (R_pos m s)) e.ge)

theorem row_eq (m : Kind) (v : Dev) (s : Site) :
    applyRow (row36 m s) v = 36*diff m v s := by
  simp only [applyRow,row36,Code.row,Ten.map,dot]
  push_cast
  rw [ρ_eq,cn_eq,x_eq,y_eq,n_eq,κ_eq,bit_eq,diff,D]
  ring

end LJ.Rigid
end
