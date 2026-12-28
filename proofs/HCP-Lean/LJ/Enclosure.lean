import LJ.MetricCode

/-! Passing from the reflected integer sum to the infinite real series. -/
noncomputable section
namespace LJ.Exact
open Finset

def shift (N : ℕ) (i : ℤ) := (i+N).toNat
@[simp] theorem shift_ix (N x : ℕ) : shift N (ix N x) = x := by
  unfold shift ix
  omega

def enc (N D P j k : ℕ) (s : Site) :=
  piece N D P j k s.1 (shift N s.2.1) (shift N s.2.2.1) (shift N s.2.2.2)

theorem units_eq (N D P j k : ℕ) :
    units N D P j k = ∑ s ∈ cube N, enc N D P j k s := by
  simp only [cube, sum_product, Fintype.sum_bool, ← side_sum, enc, shift_ix]
  rw [units, add_comm]
  simp only [part, slab, line, total_eq, piece, Bool.toNat_true, Bool.toNat_false]

theorem enc_bound (N D P j k : ℕ) (hD : 0 < D) (s : Site) (hs : s ∈ cube N) :
    let w := grid * weight j k (P/(D:ℝ)) s
    let t : ℝ := enc N D P j k s
    t ≤ w ∧ w ≤ t+1 := by
  rcases s with ⟨e,x,y,z⟩
  simp only [cube, mem_product, side, mem_Icc] at hs
  have hi (a : ℤ) (ha : -↑N ≤ a) : ix N (shift N a) = a := by unfold ix shift; omega
  have ht := piece_bound N D P j k hD e (shift N x) (shift N y) (shift N z)
  simp only [code, hi x hs.2.1.1, hi y hs.2.2.1.1, hi z hs.2.2.2.1] at ht
  exact ht

theorem finite_bracket (N D P j k : ℕ) (hD : 0 < D) :
    let A : ℝ := units N D P j k
    let B := ∑ s ∈ cube N, weight j k (P/(D:ℝ)) s
    A / grid ≤ B ∧ B ≤ (A + (2*(2*N+1)^3:ℕ)) / grid := by
  dsimp only
  rw [div_le_iff₀' grid_pos, le_div_iff₀' grid_pos, units_eq, Nat.cast_sum, mul_sum,
    ← cube_card]
  constructor
  · exact sum_le_sum (fun i hi => (enc_bound _ _ _ _ _ hD i hi).1)
  · have h := sum_le_sum (s := cube N) (fun i hi => (enc_bound N D P j k hD i hi).2)
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] using h

theorem bound {N D P j k A : ℕ} {c : ℝ} (hD : 0 < D) (hP : 0 < P) (hj : 3 ≤ j)
    (hN : 4 ≤ N) (hc : 0 < c) (hc' : c ≤ 3/5) (hcb : c ≤ 3*(P/(D:ℝ)))
    (check : units N D P j k = A) :
    (A:ℝ) / grid ≤ M j k (P/(D:ℝ)) ∧
    M j k (P/(D:ℝ)) ≤ ((A:ℝ) + (2*(2*N+1)^3:ℕ)) / grid + tail N j k (P/(D:ℝ)) c := by
  have hb : 0 < P/(D:ℝ) := by positivity
  have h := finite_bracket N D P j k hD
  dsimp only at h
  rw [check] at h
  exact ⟨h.1.trans ((weight_sum hj k hb).sum_le_tsum _ (fun s _ => weight_nn _ _ hb s)),
    (moment_tail hj k hb hc hc' hcb hN).trans (add_le_add_right h.2 _)⟩

end LJ.Exact
end
