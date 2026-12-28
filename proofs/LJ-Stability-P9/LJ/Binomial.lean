import LJ.Model

/-! A bivariate coefficient identity for the zonal kernel. -/
noncomputable section
namespace LJ.Spin
open Polynomial Finset
open scoped ComplexConjugate

def form {A : Type} [CommSemiring A] (a b : A) : A[X] := C a * X + C b

theorem cf {A : Type} [CommSemiring A] (a b : A) {n k : ℕ} (h : k ≤ n) :
    ((form a b)^n).coeff k = a^k * b^(n-k) * n.choose k := by
  rw [form,add_pow,finset_sum_coeff,
    sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le h))]
  · rw [mul_pow,← map_pow,← map_pow,← map_natCast C,coeff_mul_C,coeff_mul_C,
      coeff_C_mul_X_pow,if_pos rfl]
  · intro j _ hj
    rw [mul_pow,← map_pow,← map_pow,← map_natCast C,coeff_mul_C,coeff_mul_C,
      coeff_C_mul_X_pow,if_neg (Ne.symm hj),zero_mul,zero_mul]

def amp {A : Type} [CommSemiring A] (n k : ℕ) (a b c d : A) : A :=
  ((form a b)^k * (form c d)^(2*n-k)).coeff n

theorem product_cf {A : Type} [CommSemiring A] (n : ℕ) (a b c d : A) :
    ((form a b)^n * (form c d)^n).coeff n =
    ∑ k ∈ range (n+1), (a*d)^k * (b*c)^(n-k) * (n.choose k : A)^2 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((form a b)^n).coeff i * ((form c d)^n).coeff j)]
  apply sum_congr rfl
  intro k hk
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [cf a b h,cf c d (Nat.sub_le _ _),Nat.sub_sub_self h,Nat.choose_symm h,mul_pow,mul_pow]
  ring

theorem cf_map {A B : Type} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (n k : ℕ) (a b c d : A) :
    f (amp n k a b c d) = amp n k (f a) (f b) (f c) (f d) := by
  simp only [amp,← coeff_map,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    map_C,map_X]

theorem form_pair {A : Type} [CommSemiring A] (a b c d i j k l : A) :
    form (C a) (C b) * C (form i j) + form (C c) (C d) * C (form k l) =
    form (form (a*i+c*k) (a*j+c*l)) (form (b*i+d*k) (b*j+d*l)) := by
  simp only [form,map_add,map_mul]
  ring

theorem binomial_pair {A : Type} [CommSemiring A] (a b c d i j k l : A) (n : ℕ) :
    (∑ m ∈ range (2*n+1), amp n m a b c d * amp n m i j k l * (Nat.choose (2*n) m : A)) =
    (∑ m ∈ range (n+1), ((a*i+c*k)*(b*j+d*l))^m * ((a*j+c*l)*(b*i+d*k))^(n-m) *
      (n.choose m : A)^2) * (Nat.choose (2*n) n : A) := by
  have h := congrArg (fun p : (A[X])[X] => ((p^(2*n)).coeff n).coeff n)
    (form_pair a b c d i j k l)
  dsimp only at h
  rw [cf _ _ (by omega : n ≤ 2*n),show 2*n-n=n by omega,← map_natCast C,coeff_mul_C,
    product_cf,add_pow,finset_sum_coeff,finset_sum_coeff] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun m _ => ?_
  rw [mul_pow,mul_pow,show (↑((2*n).choose m) : (A[X])[X]) = C (C (↑((2*n).choose m) : A)) by simp,
    ← map_pow,← map_pow,mul_mul_mul_comm,← map_mul,coeff_mul_C,coeff_mul_C]
  rw [coeff_mul_C]
  change _ = (amp n m (C a) (C b) (C c) (C d) * _).coeff n * _
  rw [← cf_map, coeff_C_mul]
  rfl

end LJ.Spin
end
