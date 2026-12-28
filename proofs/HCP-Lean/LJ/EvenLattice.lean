import LJ.Symmetry
import LJ.FCCBest

/-! Two exact coordinates for the even-sum cubic lattice, with a common normalisation. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


namespace Cubic

@[ext] structure Point where
  a : ℤ
  b : ℤ
  d : ℤ
  even : (a+b+d)%2=0

def splitSite (x y n : ℤ) : Site := (decide (n%2=1),x,y,n/2)
def n (p : Point) := (p.a+p.b+p.d)/2
def norm (p : Point) := ((p.a:ℝ)^2+(p.b:ℝ)^2+(p.d:ℝ)^2)/2

def square : Site ≃ Point where
  toFun s := ⟨s.2.1+s.2.2.1+bit s,s.2.1-s.2.2.1,2*s.2.2.2+bit s,by omega⟩
  invFun p := splitSite ((p.a+p.b)/2) ((p.a-p.b)/2) p.d
  left_inv := by
    rintro ⟨_|_,i,j,k⟩ <;> simp [splitSite,bit] <;> omega
  right_inv := by
    intro p
    have h := p.even
    by_cases e : p.d%2=1 <;> ext <;> simp [splitSite,bit,e] <;> omega

def triangular : Site ≃ Point where
  toFun s := ⟨-s.2.1-s.2.2.1,s.2.1+(2*s.2.2.2+bit s),s.2.2.1+(2*s.2.2.2+bit s),by omega⟩
  invFun p := splitSite (p.b-n p) (p.d-n p) (n p)
  left_inv := by
    rintro ⟨_|_,i,j,k⟩ <;> simp [splitSite,n,bit] <;> omega
  right_inv := by
    intro p
    have h := p.even
    by_cases e : n p%2=1 <;> ext <;> simp [splitSite,bit,e] <;> simp only [n] at * <;> omega

def encode (m : Kind) : Site ≃ Point := if m = .sq then square else triangular

theorem encode_norm {m : Kind} (h : m ≠ .aba) (s : Site) : norm (encode m s) = R m s := by
  cases m
  · contradiction
  · simp [encode,triangular,norm,R,ρ,κ,c,x,y,i,j,shift,bit_eq,layer]
    ring
  simp [encode,square,norm,R,ρ,κ,c,x,y,i,j,shift,bit_eq,layer]
  ring

def minus : Equiv.Perm Point where
  toFun p := ⟨-p.a,-p.b,-p.d,by have := p.even;omega⟩
  invFun p := ⟨-p.a,-p.b,-p.d,by have := p.even;omega⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def flipA : Equiv.Perm Point where
  toFun p := ⟨-p.a,p.b,p.d,by have := p.even;omega⟩
  invFun p := ⟨-p.a,p.b,p.d,by have := p.even;omega⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def flipB : Equiv.Perm Point where
  toFun p := ⟨p.a,-p.b,p.d,by have := p.even;omega⟩
  invFun p := ⟨p.a,-p.b,p.d,by have := p.even;omega⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def cycle : Equiv.Perm Point where
  toFun p := ⟨p.b,p.d,p.a,by have := p.even;omega⟩
  invFun p := ⟨p.d,p.a,p.b,by have := p.even;omega⟩
  left_inv p := rfl
  right_inv p := rfl

theorem minus_norm (p : Point) : norm (minus p) = norm p := by simp [norm,minus]
theorem flipA_norm (p : Point) : norm (flipA p) = norm p := by simp [norm,flipA]
theorem flipB_norm (p : Point) : norm (flipB p) = norm p := by simp [norm,flipB]
theorem cycle_norm (p : Point) : norm (cycle p) = norm p := by simp [norm,cycle]; ring

theorem minus_flag (m : Kind) (p : Point) :
    flag ((encode m).symm (minus p)) = flag ((encode m).symm p) := by
  have h := p.even
  by_cases b : m = .sq <;> simp [encode,b,minus,triangular,square,splitSite,flag,n]
  all_goals split_ifs <;> first | rfl | omega

end Cubic

end LJ.Rigid
end
