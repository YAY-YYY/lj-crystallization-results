import LJ.FineRound

/-! Summing the certified per-site intervals over both cosets of a finite cube. -/
noncomputable section
namespace LJ.Ewald
open Set Real
set_option maxHeartbeats 2400000


open Finset
namespace Code

def enc (N j k : ℕ) (hi : Bool) (s : Site) :=
  piece j k hi (Exact.u N s.1.toNat (Exact.shift N s.2.1) (Exact.shift N s.2.2.1))
    (Exact.v N s.1.toNat (Exact.shift N s.2.2.2))

theorem total_eq (N j k : ℕ) (hi : Bool) :
    total N j k hi = ∑ s ∈ cube N, enc N j k hi s := by
  simp only [cube,sum_product,Fintype.sum_bool,← Exact.side_sum,enc,Exact.shift_ix]
  rw [total,add_comm]
  simp only [part,slab,line,Exact.total_eq,Bool.toNat_true,Bool.toNat_false]

theorem enc_ok (N j k : ℕ) (s : Site) (h : s ∈ cube N) :
    (enc N j k false s:ℝ) ≤ G*aim j k s ∧
    G*aim j k s ≤ (enc N j k (high j) s:ℝ)+1 := by
  rcases s with ⟨e,x,y,z⟩
  simp only [cube,mem_product,side,Finset.mem_Icc] at h
  have l (a : ℤ) (ha : -↑N ≤ a) : Exact.ix N (Exact.shift N a) = a := by
    unfold Exact.ix Exact.shift
    omega
  apply piece_ok
  · simpa only [Exact.code,l x h.2.1.1,l y h.2.2.1.1,l z h.2.2.2.1] using
      Exact.u_real N e (Exact.shift N x) (Exact.shift N y) (Exact.shift N z)
  simpa only [Exact.code,l x h.2.1.1,l y h.2.2.1.1,l z h.2.2.2.1] using
    Exact.v_real N e (Exact.shift N x) (Exact.shift N y) (Exact.shift N z)

theorem bracket (N j k : ℕ) :
    (total N j k false:ℝ)/G ≤ ∑ s ∈ cube N, aim j k s ∧
    (∑ s ∈ cube N, aim j k s) ≤ ((total N j k (high j):ℝ)+(2*(2*N+1)^3:ℕ))/G := by
  rw [div_le_iff₀' G_pos,le_div_iff₀' G_pos,total_eq,total_eq,Nat.cast_sum,Nat.cast_sum,
    mul_sum,← cube_card]
  constructor
  · exact sum_le_sum fun s h => (enc_ok N j k s h).1
  have g := sum_le_sum (s := cube N) (fun s h => (enc_ok N j k s h).2)
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using g

end Code

end LJ.Ewald
end
