import LJ.FCMetric

/-! Integer divisions and the infinite FCC energy. -/
noncomputable section
namespace LJ.Exact
open Finset FCC

theorem fcQ_real (N : ℕ) (e : Bool) (i j k : ℕ) :
    (fcQ N e.toNat i j k : ℝ) = 4*R (code N e i j k) := by
  simp only [fcQ,Nat.cast_add,Nat.cast_mul,square_real]
  cases e <;> simp [R,code,ix,layer,flag] <;> ring

theorem fcVal_bound (N p : ℕ) (e : Bool) (i j k : ℕ) :
    let v : ℝ := fcVal N p e.toNat i j k
    let w := (grid:ℝ) * FCC.term p (code N e i j k)
    v ≤ w ∧ w ≤ v+1 := by
  have h := floor_bound (grid*4^p) (fcQ N e.toNat i j k^p)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,fcQ_real,mul_pow] at h
  push_cast at h
  rw [mul_comm (4^p:ℝ),mul_div_mul_right _ _ (by positivity : (4:ℝ)^p ≠ 0)] at h
  simpa only [fcVal,FCC.term,← mul_div_assoc,mul_one] using h

def fcEnc (N p : ℕ) (s : Site) :=
  fcVal N p s.1.toNat (shift N s.2.1) (shift N s.2.2.1) (shift N s.2.2.2)

theorem fcUnits_eq (N p : ℕ) : fcUnits N p = ∑ s ∈ cube N, fcEnc N p s := by
  simp only [cube, sum_product, Fintype.sum_bool, ← side_sum, fcEnc, shift_ix]
  rw [fcUnits, add_comm]
  simp only [fcPart,fcSlab,total_eq,Bool.toNat_true,Bool.toNat_false]

theorem fcEnc_bound (N p : ℕ) (s : Site) (hs : s ∈ cube N) :
    let v : ℝ := fcEnc N p s
    let w := grid * FCC.term p s
    v ≤ w ∧ w ≤ v+1 := by
  rcases s with ⟨e,x,y,z⟩
  simp only [cube, mem_product, side, mem_Icc] at hs
  have hi (a : ℤ) (ha : -↑N ≤ a) : ix N (shift N a) = a := by unfold ix shift; omega
  have ht := fcVal_bound N p e (shift N x) (shift N y) (shift N z)
  simp only [code,hi x hs.2.1.1,hi y hs.2.2.1.1,hi z hs.2.2.2.1] at ht
  exact ht

theorem fcFinite (N p : ℕ) :
    let u : ℝ := fcUnits N p
    let t := ∑ s ∈ cube N, FCC.term p s
    u/grid ≤ t ∧ t ≤ (u + (2*(2*N+1)^3:ℕ))/grid := by
  dsimp only
  rw [div_le_iff₀' grid_pos,le_div_iff₀' grid_pos,fcUnits_eq,Nat.cast_sum,mul_sum,← cube_card]
  constructor
  · exact sum_le_sum (fun i hi => (fcEnc_bound _ _ _ hi).1)
  · have h := sum_le_sum (s := cube N) (fun i hi => (fcEnc_bound N p i hi).2)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using h

theorem fcBound {N p t : ℕ} (hN : 4 ≤ N) (hp : 3 ≤ p) (hc : fcUnits N p = t) :
    (t:ℝ)/grid ≤ A p ∧ A p ≤ ((t:ℝ)+(2*(2*N+1)^3:ℕ))/grid + 18*K p N/(N:ℝ)^3 := by
  have h := fcFinite N p
  dsimp only at h
  rw [hc] at h
  have hpos : 0 < N := by omega
  refine ⟨h.1.trans ((FCC.summable hp).sum_le_tsum _ (fun s _ => term_nn p s)),?_⟩
  exact (cube_tail (FCC.summable hp) (term_nn _) hpos
    (by unfold K;positivity : 0 ≤ K p N) (shell hp hN)).trans (add_le_add_right h.2 _)

end LJ.Exact
end
