import LJ.Symmetry

/-! Horizontal rotations by one third turn and reflection in the central layer of HCP. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000


namespace Hex

def rot : Equiv.Perm Site where
  toFun s := (s.1,-s.2.1-s.2.2.1-bit s,s.2.1,s.2.2.2)
  invFun s := (s.1,s.2.2.1,-s.2.1-s.2.2.1-bit s,s.2.2.2)
  left_inv := by rintro ⟨b,i,j,k⟩; simp [bit]; ring
  right_inv := by rintro ⟨b,i,j,k⟩; simp [bit]; ring

def reflect : Equiv.Perm Site where
  toFun s := (s.1,s.2.1,s.2.2.1,-s.2.2.2-bit s)
  invFun s := (s.1,s.2.1,s.2.2.1,-s.2.2.2-bit s)
  left_inv := by rintro ⟨b,i,j,k⟩; simp [bit]
  right_inv := by rintro ⟨b,i,j,k⟩; simp [bit]

theorem rot_x (s : Site) : x .aba (rot s) = -(x .aba s+3*y .aba s)/2 := by
  simp [x,y,i,j,shift,rot,bit_eq,flag]
  ring

theorem rot_y (s : Site) : y .aba (rot s) = (x .aba s-y .aba s)/2 := by
  simp [x,y,i,j,shift,rot,flag]

theorem rot_layer (s : Site) : layer (rot s) = layer s := rfl
theorem rot_flag (s : Site) : flag (rot s) = flag s := rfl
theorem rot_rho (s : Site) : ρ .aba (rot s) = ρ .aba s := by
  simp [ρ,κ,rot_x,rot_y]
  ring

theorem flip_layer (s : Site) : layer (reflect s) = -layer s := by
  simp [reflect,layer,bit_eq,flag]
  ring

theorem flip_flag (s : Site) : flag (reflect s) = flag s := rfl
theorem flip_rho (s : Site) : ρ .aba (reflect s) = ρ .aba s := rfl

theorem rot_Q (X L : ℝ) (s : Site) : Q .aba X L (rot s) = Q .aba X L s := by
  rw [Q,Q,rot_rho,rot_layer]

theorem flip_Q (X L : ℝ) (s : Site) : Q .aba X L (reflect s) = Q .aba X L s := by
  rw [Q,Q,flip_rho,flip_layer,neg_sq]

def residual (v : Dev) (s : Site) :=
  v.t*(ρ .aba s-c .aba*layer s^2)+v.l*layer s^2+2*flag s*layer s*v.r

theorem sum_rot (v : Dev) (s : Site) :
    D .aba v s+D .aba v (rot s)+D .aba v (rot (rot s)) = 3*residual v s := by
  simp only [D,residual,rot_x,rot_y,rot_rho,rot_layer,rot_flag]
  rw [show κ .aba = 3 by simp [κ]]
  ring

theorem three_drive (X L : ℝ) (v : Dev) (s : Site) :
    three rot (drive .aba X L v) s = slope (Q .aba X L s)*residual v s := by
  simp only [three,drive,rot_Q,← mul_add,sum_rot]
  ring

theorem sym_drive (X b : ℝ) (v : Dev) (s : Site) :
    two reflect (three rot (drive .aba X (X*(1/3+b)) v)) s =
      v.t*(slope (X*LJ.q b s)*LJ.q b s) +
      (v.l-v.t*(1/3+b))*(slope (X*LJ.q b s)*vert s) := by
  simp only [two,three_drive,flip_Q,residual,flip_layer,flip_flag,flip_rho,Q_aba]
  have h : ρ .aba s = horiz s := by
    simp [ρ,x,y,κ,i,j,shift,horiz,rowX,rowY]
    ring
  rw [h,show c .aba = 1/3 by simp [c]]
  generalize slope (X*LJ.q b s) = z
  unfold LJ.q vert
  ring

end Hex

end LJ.Rigid
end
