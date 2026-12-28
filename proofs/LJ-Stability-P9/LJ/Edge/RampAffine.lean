import LJ.Edge.RampBase

/-! Affine inequalities on intervals. Positive and negative parts of the signed
coefficients are separated so the kernel evaluates only natural arithmetic
after the initial sign split. The same tests can certify exact agreement. -/
namespace LJ.Edge.Ramp

/-- With eq = true check both directions. -/
def ok (eq : Bool) (a b : ℕ) : Bool := if eq then a == b else Nat.ble a b

def ends (eq : Bool) (A B C D u v : ℕ) : Bool :=
  ok eq (A+B*u) (C+D*u) && ok eq (A+B*v) (C+D*v)

def exterior (eq : Bool) (k : ℕ) (c m : ℤ) (u v : ℕ) : Bool :=
  ends eq (k*X*c.toNat) m.toNat (k*X*(-c).toNat) (-m).toNat u v

def secant (eq : Bool) (p q : Knot) (k : ℕ) (c m : ℤ) (n u v : ℕ) : Bool :=
  let width := Y*(q.1-p.1)
  let A := k*X*(n*q.2*p.1 + c.toNat*width)
  let B := n*X*p.2 + m.toNat*width
  let C := k*X*(n*p.2*q.1 + (-c).toNat*width)
  let D := n*X*q.2 + (-m).toNat*width
  ends eq A B C D u v

noncomputable def grid (k : ℕ) (x : ℝ) := k*(X*x)
noncomputable def affine (c m : ℤ) (n : ℕ) (x : ℝ) := ((c:ℝ)+m*x)/n

def Rel (eq : Bool) (a b : ℝ) : Prop := a ≤ b ∧ (eq = true → b ≤ a)

variable {eq : Bool} {k n u v : ℕ} {x : ℝ} {c m : ℤ} {p q : Knot}

theorem split_int (a : ℤ) : (a.toNat:ℝ) - ((-a).toNat:ℝ) = (a:ℝ) := by
  exact_mod_cast Int.toNat_sub_toNat_neg a

theorem ok_sound {a b : ℕ} (he : ok eq a b = true) : Rel eq (a:ℝ) (b:ℝ) := by
  cases eq with
  | false =>
    simp only [ok,Bool.false_eq_true,if_false,Nat.ble_eq] at he
    exact ⟨Nat.cast_le.mpr he,by simp⟩
  | true =>
    simp only [ok,if_true,beq_iff_eq] at he
    rw [he]
    exact ⟨le_rfl,fun _ => le_rfl⟩

theorem linear_le {A B C D : ℝ} (hu : u ≤ x) (hv : x ≤ v)
    (ha : A+B*u ≤ C+D*u) (hb : A+B*v ≤ C+D*v) : A+B*x ≤ C+D*x := by
  rcases le_total B D with h|h
  · linarith only [ha, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
  · linarith only [hb, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv)]

theorem ends_sound {A B C D : ℕ} (he : ends eq A B C D u v = true)
    (hu : u ≤ x) (hv : x ≤ v) : Rel eq ((A:ℝ)+B*x) ((C:ℝ)+D*x) := by
  obtain ⟨hl,hh⟩ := Bool.and_eq_true _ _ |>.mp he
  have hl' := ok_sound hl
  have hh' := ok_sound hh
  push_cast at hl' hh'
  exact ⟨linear_le hu hv hl'.1 hh'.1,fun t => linear_le hu hv (hl'.2 t) (hh'.2 t)⟩

theorem exterior_sound (hk : 0 < k) (hn : 0 < n)
    (he : exterior eq k c m u v = true) (hu : u ≤ grid k x) (hv : grid k x ≤ v) :
    Rel eq (affine c m n x) 0 := by
  have ht := ends_sound he hu hv
  unfold grid at ht
  push_cast at ht
  rw [affine,← split_int c,← split_int m]
  constructor
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hn),zero_mul]
    apply (mul_le_mul_iff_of_pos_left (mul_pos (Nat.cast_pos.mpr hk) X_pos)).mp
    linear_combination ht.1
  · intro heq
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn),zero_mul]
    apply (mul_le_mul_iff_of_pos_left (mul_pos (Nat.cast_pos.mpr hk) X_pos)).mp
    linear_combination ht.2 heq

theorem secant_sound (hpq : p.1 < q.1) (hk : 0 < k) (hn : 0 < n)
    (he : secant eq p q k c m n u v = true) (hu : u ≤ grid k x) (hv : grid k x ≤ v) :
    Rel eq (affine c m n x) (interp p q x) := by
  have ht := ends_sound he hu hv
  unfold grid at ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hpq.le] at ht
  have hw := sub_pos.mpr (Nat.cast_lt.mpr hpq : (p.1:ℝ) < q.1)
  rw [affine,interp,← split_int c,← split_int m]
  constructor
  · rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (mul_pos hw Y_pos)]
    apply (mul_le_mul_iff_of_pos_left (mul_pos (Nat.cast_pos.mpr hk) X_pos)).mp
    linear_combination ht.1
  · intro heq
    rw [div_le_div_iff₀ (mul_pos hw Y_pos) (Nat.cast_pos.mpr hn)]
    apply (mul_le_mul_iff_of_pos_left (mul_pos (Nat.cast_pos.mpr hk) X_pos)).mp
    linear_combination ht.2 heq

theorem grid_lt (hk : 0 < k) {i : ℕ} : grid k x < (k*i:ℕ) ↔ X*x < (i:ℝ) := by
  rw [grid,Nat.cast_mul,mul_lt_mul_iff_of_pos_left (Nat.cast_pos.mpr hk)]

theorem le_grid (hk : 0 < k) {i : ℕ} : (↑(k*i:ℕ):ℝ) ≤ grid k x ↔ (i:ℝ) ≤ X*x := by
  rw [grid,Nat.cast_mul,mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hk)]

end LJ.Edge.Ramp
