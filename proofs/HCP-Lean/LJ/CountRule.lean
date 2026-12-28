import LJ.BallBound

/-! Interface between integer witnesses and counts of atoms. -/
noncomputable section
namespace LJ.IP

theorem from_covers (C : Cell) {p : Poly} {a b m : ℤ} {s L R : ℝ}
    {d₀ d₁ d₂ k₁ k₂ : ℕ} {xs ys zs : List ℕ}
    (hs : 0 < s) (hR : 0 < R) (ha : a*s^12 = L) (hb : b*s^6 = 2*L)
    (h : cover p d₀ none 0 xs = true)
    (hi : cover (residual p a b m) d₁ (some k₁) 0 ys = true)
    (ho : cover (residual p a b 0) d₂ none k₂ zs = true)
    (hd : 0 < d₀ ∧ 0 < d₁ ∧ 0 < d₂)
    (h₁ : (R/s)^2 = (k₁:ℝ)/d₁) (h₂ : (R/s)^2 = (k₂:ℝ)/d₂) :
    0 ≤ 2*L*C.energy + (atZero p 0:ℝ) + (C.near R).card*(m:ℝ) := by
  apply ball_bound C hs hR ha hb (spec_sound hd.1 h)
  · intro x hx he
    rw [h₁] at he
    exact cover_sound hd.2.1 hi x (by simpa using hx) (by simpa using he)
  intro x hx
  rw [h₂] at hx
  exact cover_sound hd.2.2 ho x hx (by simp)

theorem count_consequence {C : Cell} {L m Z R : ℝ} {n : ℕ}
    (h : 0 ≤ 2*L*C.energy + Z + (C.near R).card*m)
    (he : C.energy ≤ -(861 / 100))
    (hl : 0 < L) (hb : Z + n*m < 2*L*(861 / 100)) :
    (n:ℝ)*m < (C.near R).card*m := by
  linarith only [h,hb,mul_le_mul_of_nonneg_left he hl.le]

theorem count_hi {C : Cell} {L m Z R : ℝ} {n : ℕ}
    (h : 0 ≤ 2*L*C.energy + Z + (C.near R).card*m)
    (he : C.energy ≤ -(861 / 100))
    (hl : 0 < L) (hm : m < 0) (hb : Z + n*m < 2*L*(861 / 100)) :
    (C.near R).card < n := by
  by_contra! hle
  exact not_le_of_gt (count_consequence h he hl hb) (mul_le_mul_of_nonpos_right (by exact_mod_cast hle) hm.le)

theorem count_lo {C : Cell} {L m Z R : ℝ} {n : ℕ}
    (h : 0 ≤ 2*L*C.energy + Z + (C.near R).card*m)
    (he : C.energy ≤ -(861 / 100))
    (hl : 0 < L) (hm : 0 < m) (hb : Z + n*m < 2*L*(861 / 100)) :
    n < (C.near R).card := by
  have hh := lt_of_mul_lt_mul_right (count_consequence h he hl hb) hm.le
  exact_mod_cast hh

end LJ.IP
end
