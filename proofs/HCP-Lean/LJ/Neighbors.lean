import LJ.Rad

/-! The first shell consists of twelve listed sites. Every other nonzero reference site has squared length at least two. -/
noncomputable section
namespace LJ.Rigid
open Set Real
set_option maxHeartbeats 2400000

open Finset

def center (m : Kind) : List Site :=
  if m = .sq then [(false,-1,0,0),(false,1,0,0),(false,0,-1,0),(false,0,1,0)]
  else [(false,-1,0,0),(false,1,0,0),(false,0,-1,0),(false,0,1,0),(false,1,-1,0),(false,-1,1,0)]

def above (m : Kind) (k : ℤ) : List Site :=
  if m = .sq then [(true,0,0,k),(true,-1,0,k),(true,0,-1,k),(true,-1,-1,k)]
  else [(true,0,0,k),(true,-1,0,k),(true,0,-1,k)]

def below (m : Kind) : List Site :=
  if m = .abc then [(true,0,0,-1),(true,1,0,-1),(true,0,1,-1)]
  else above m (-1)

def bonds (m : Kind) := center m ++ above m 0 ++ below m
def nn (m : Kind) := (bonds m).toFinset

theorem nodup (m : Kind) : (bonds m).Nodup := by cases m <;> decide +kernel
theorem nn_count (m : Kind) : (nn m).card = 12 := by cases m <;> decide +kernel

theorem nnData (m : Kind) : ∀ s ∈ nn m,
    rad36 m s = 36 ∧ (Code.n (bit s) s.2.2.2)^2 = bit s :=
  by cases m <;> decide +kernel

theorem inner (m : Kind) : ∀ s ∈ cube 1, s = origin ∨ s ∈ nn m ∨ 72 ≤ rad36 m s :=
  by cases m <;> decide +kernel

variable {m : Kind} {s : Site}

theorem nn_eq (h : s ∈ nn m) : R m s = 1 ∧ layer s^2 = flag s := by
  obtain ⟨e,f⟩ := nnData m s h
  have k := rad_eq m s
  rw [e,Nat.cast_ofNat] at k
  have l := congrArg (fun n : ℤ => (n:ℝ)) f
  dsimp only at l
  rw [Int.cast_pow,n_eq,bit_eq] at l
  exact ⟨by linarith,l⟩

theorem nn_Q (h : s ∈ nn m) (X L : ℝ) : Q m X L s = if s.1 then L else X := by
  obtain ⟨e,f⟩ := nn_eq h
  unfold R at e
  unfold Q
  rw [f,flag] at e ⊢
  by_cases b : s.1 = true
  · simp only [if_pos b] at e ⊢
    linear_combination X*e
  · simp only [if_neg b] at e ⊢
    linear_combination X*e

theorem nn_diff (h : s ∈ nn m) (v : Dev) : diff m v s = D m v s := by
  simp only [diff,(nn_eq h).2,sub_self,zero_mul,add_zero]

private theorem shift_bound {a : ℤ} {t : ℝ} (h : a.natAbs ≥ 2)
    (h1 : -1/3 ≤ t) (h2 : t ≤ 1/3) :
    (5/3:ℝ)^2 ≤ ((a:ℝ)+t)^2 := by
  rcases (show a ≤ -2 ∨ 2 ≤ a by omega) with u|u
  · have v : (a:ℝ) ≤ -2 := by exact_mod_cast u
    nlinarith
  · have v : (2:ℝ) ≤ a := by exact_mod_cast u
    nlinarith

private theorem shift_bound' {a : ℤ} {t : ℝ} (h : a.natAbs ≥ 2)
    (h1 : 0 ≤ t) (h2 : t ≤ 1/2) :
    (3/2:ℝ)^2 ≤ ((a:ℝ)+t)^2 := by
  rcases (show a ≤ -2 ∨ 2 ≤ a by omega) with u|u
  · have v : (a:ℝ) ≤ -2 := by exact_mod_cast u
    nlinarith
  · have v : (2:ℝ) ≤ a := by exact_mod_cast u
    nlinarith

private theorem ij_lt (h : R m s < 2) (n1 : -1 ≤ layer s) (n2 : layer s ≤ 1) :
    s.2.1.natAbs ≤ 1 ∧ s.2.2.1.natAbs ≤ 1 := by
  have f := flag_range s
  have k : ρ m s < 2 := by
    unfold R at h
    linarith only [h,mul_nonneg (show 0 ≤ 1-c m by linarith [c_range m]) (sq_nonneg (layer s))]
  by_cases e : m = .sq
  · have a : 0 ≤ shift m s := by rw [shift,if_pos e]; linarith
    have b : shift m s ≤ 1/2 := by rw [shift,if_pos e]; linarith
    simp only [ρ,x,y,κ,if_pos e,one_mul] at k
    constructor <;> by_contra! g
    · have z : (3/2:ℝ)^2 ≤ i m s^2 := shift_bound' g a b
      nlinarith [sq_nonneg (j m s)]
    · have z : (3/2:ℝ)^2 ≤ j m s^2 := shift_bound' g a b
      nlinarith [sq_nonneg (i m s)]
  have ab : -1/3 ≤ shift m s ∧ shift m s ≤ 1/3 := by
    rw [shift,if_neg e]; split <;> constructor <;> linarith
  simp only [ρ,x,y,κ,if_neg e] at k
  constructor <;> by_contra! g
  · have z : (5/3:ℝ)^2 ≤ i m s^2 := shift_bound g ab.1 ab.2
    nlinarith [sq_nonneg (j m s+i m s/2)]
  · have z : (5/3:ℝ)^2 ≤ j m s^2 := shift_bound g ab.1 ab.2
    nlinarith [sq_nonneg (i m s+j m s/2)]

theorem cases_site (m : Kind) (s : Site) : s = origin ∨ s ∈ nn m ∨ 2 ≤ R m s := by
  by_cases h : 2 ≤ R m s
  · exact .inr (.inr h)
  have p : layer s^2 < 4 := by linarith [vert_le m s]
  have k : (Code.n (bit s) s.2.2.2)^2 < 4 := by rw [← n_eq] at p; exact_mod_cast p
  have n : -1 ≤ Code.n (bit s) s.2.2.2 ∧ Code.n (bit s) s.2.2.2 ≤ 1 := by
    constructor <;> by_contra! h' <;> nlinarith
  have e : -1 ≤ layer s ∧ layer s ≤ 1 := by rw [← n_eq]; exact_mod_cast n
  have l := ij_lt (lt_of_not_ge h) e.1 e.2
  have r : s.2.2.2.natAbs ≤ 1 := by
    have v : 0 ≤ bit s ∧ bit s ≤ 1 := by unfold bit; cases s.1 <;> decide
    unfold Code.n at n
    omega
  have c : s ∈ cube 1 := by rw [mem_cube,depth]; omega
  refine (inner m s c).imp_right (Or.imp_right fun t => ?_)
  have a : (72:ℝ) ≤ rad36 m s := by exact_mod_cast t
  rw [rad_eq] at a
  linarith

end LJ.Rigid
end
