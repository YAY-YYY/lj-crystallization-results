import LJ.Model

/-! Signed coefficient detection in a Kronecker substitution.
The spacing is one bit above the strict bound on the sum of absolute coefficients. -/
namespace LJ.Pack

def radix (b : ℕ) := 2^(b+1)
def marks (b n : ℕ) : ℕ := (radix b ^ n - 1) / (radix b - 1) * 2^b

theorem radix_eq (b : ℕ) : radix b = 2^b * 2 := pow_succ _ _
theorem radix_gt (b : ℕ) : 1 < radix b := by
  rw [radix_eq]
  have : 0 < 2^b := by positivity
  omega

theorem geometric (d n : ℕ) (hd : 1 < d) :
    (d^n - 1) / (d-1) * (d-1) = d^n - 1 := by
  have he : d - 1 ∣ d^n - 1 := by
    have h := sub_dvd_pow_sub_pow (d:ℤ) 1 n
    rw [one_pow, ← Nat.cast_one (R:=ℤ), ← Nat.cast_pow, ← Nat.cast_sub hd.le,
      ← Nat.cast_sub (Nat.one_le_pow n d (by omega))] at h
    exact_mod_cast h
  exact Nat.div_mul_cancel he

theorem marks_succ (b n : ℕ) :
    marks b (n+1) = 2^b + radix b * marks b n := by
  let d := radix b
  have hd := radix_gt b
  have h : (d^(n+1)-1)/(d-1) = 1 + d*((d^n-1)/(d-1)) := by
    refine Nat.div_eq_of_eq_mul_left (by unfold d; omega) ?_
    rw [add_mul,one_mul,mul_assoc,geometric d n hd,pow_succ',Nat.mul_sub_left_distrib,mul_one]
    have h1 := Nat.one_le_pow n d (lt_trans Nat.zero_lt_one hd)
    have h2 := Nat.mul_le_mul_left d h1
    change 1 < d at hd
    omega
  unfold marks
  rw [h,add_mul,one_mul,mul_assoc]

theorem marks_bit {i n : ℕ} (b : ℕ) (h : i < n) :
    (marks b n).testBit (b + (b+1)*i) = true := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [marks_succ,radix_eq,mul_assoc,mul_zero,add_zero,
        show 2^b+2^b*(2*marks b n) = 2^b*(1+2*marks b n) by ring,
        Nat.testBit_two_pow_mul,Nat.sub_self,Nat.testBit_zero,Nat.add_mul_mod_self_left]
      simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show b+(b+1)*(i+1) = b+(b+1)*i+(b+1) by ring, Nat.testBit_add,marks_succ]
      change ((2^b + radix b * marks b n) / radix b).testBit _ = _
      rw [Nat.add_mul_div_left _ _ (by have := radix_gt b; omega),
        Nat.div_eq_of_lt (by rw [radix_eq]; exact lt_mul_of_one_lt_right (by positivity) (by norm_num)),zero_add]
      exact ih (by omega)

theorem testBit_rem {x j : ℕ} :
    x.testBit j = true ↔ 2^j ≤ x % 2^(j+1) := by
  have hj : 0 < 2^j := by positivity
  rw [← zero_add j,Nat.testBit_add,Nat.testBit_zero,decide_eq_true_eq,zero_add,
    pow_succ,← Nat.mod_mul_right_div_self]
  constructor
  · intro h
    exact le_of_not_gt fun e => by rw [Nat.div_eq_of_lt e] at h; contradiction
  · intro h
    exact Nat.div_eq_of_lt_le (by simpa using h)
      (by rw [show 1+1=2 by rfl,mul_comm 2];exact Nat.mod_lt _ (by positivity))

theorem upper_digit {x b n i : ℕ} (ht : x &&& marks b n = 0) (hi : i < n) :
    x % (radix b ^ (i+1)) < 2^b * radix b ^ i := by
  have h := congrArg (fun a : ℕ => a.testBit (b+(b+1)*i)) ht
  simp only [Nat.testBit_and,marks_bit b hi,Bool.and_true,Nat.zero_testBit] at h
  have hh := lt_of_not_ge (mt testBit_rem.mpr (Bool.eq_false_iff.mp h))
  rw [show b+(b+1)*i+1 = (b+1)*(i+1) by ring,pow_mul,pow_add 2 b ((b+1)*i),pow_mul] at hh
  exact hh

end LJ.Pack

