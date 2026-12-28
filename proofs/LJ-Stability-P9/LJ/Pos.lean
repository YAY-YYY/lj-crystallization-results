import LJ.Pack

namespace LJ.Pack
open Finset

def check (e : Cfg) (p : P) : Bool :=
  p.deg.1 < e.m && p.deg.2.1 < e.m &&
  p.mass < (↑(2^e.b:ℕ):ℤ) && 0 ≤ p.code &&
  (p.code.toNat &&& marks e.b (slot e p.deg + 1) == 0)

def pointOK (t : Point) : Prop := 0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2

variable {e : Cfg} {t : Point} {p : P} {r : ℝ}

theorem value_nonneg (ht : pointOK t) (a : Index) : 0 ≤ value t a :=
  mul_nonneg (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg ht.2.1 _)) (pow_nonneg ht.2.2 _)

theorem slot_mono {a b : Index} (h : a ≤ b) : slot e a ≤ slot e b :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_left _ (Nat.add_le_add h.2.1 (Nat.mul_le_mul_left _ h.2.2)))

theorem inject {a b c d m : ℕ} (ha : a < m) (hb : b < m)
    (hs : a + m*c = b + m*d) : a = b ∧ c = d := by
  have h := congrArg (· % m) hs
  dsimp only at h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
  subst a
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hs)⟩

theorem slot_inj {a b : Index} (hx : p.deg.1 < e.m) (hy : p.deg.2.1 < e.m)
    (ha : a ≤ p.deg) (hb : b ≤ p.deg) (hs : slot e a = slot e b) : a = b := by
  obtain ⟨h1, hs'⟩ := inject (lt_of_le_of_lt ha.1 hx) (lt_of_le_of_lt hb.1 hx) hs
  obtain ⟨h2,h3⟩ := inject (lt_of_le_of_lt ha.2.1 hy) (lt_of_le_of_lt hb.2.1 hy) hs'
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem Rep.nonneg (h : Rep e t p r) (ht : pointOK t) (hc : check e p = true) :
    0 ≤ r := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hx,hy⟩,hm⟩,h0⟩,hmask⟩ := hc
  push_cast at hm
  obtain ⟨ι, fi, w, a, ha, hw, hcode, hv⟩ := h
  let n := slot e p.deg + 1
  let g (i : ι) := slot e (a i)
  let F (j : ℕ) := univ.filter (fun i => g i = j)
  let C (j : ℕ) := ∑ i ∈ F j, w i
  have hmap : ∀ i ∈ univ, g i ∈ range n :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (slot_mono (ha i)))
  have hC (j : ℕ) (_ : j < n) : |C j| < (2:ℤ)^e.b := by
    refine lt_of_le_of_lt (abs_sum_le_sum_abs w (F j)) ?_
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hw hm)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  have he : p.code = ∑ j ∈ range n, C j * (radix e.b : ℤ)^j := by
    rw [hcode,← sum_fiberwise_of_maps_to hmap]
    apply sum_congr rfl
    intro j _
    unfold C
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [show slot e (a i) = j from (mem_filter.mp hi).2]
  have hs := sign C hC p.code he h0 hmask
  rw [hv,← sum_fiberwise_of_maps_to hmap]
  apply sum_nonneg
  intro j hj
  change 0 ≤ ∑ i ∈ F j, (w i:ℝ)*value t (a i)
  rcases (F j).eq_empty_or_nonempty with hf|⟨k,hk⟩
  · simp [hf]
  have hh : 0 ≤ (C j:ℝ) := Int.cast_nonneg.mpr (hs j (mem_range.mp hj))
  refine le_trans (mul_nonneg hh (value_nonneg ht (a k))) (le_of_eq ?_)
  unfold C
  rw [Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  have heq : a k = a i := slot_inj hx hy (ha k) (ha i)
    (Eq.trans (mem_filter.mp hk).2 (mem_filter.mp hi).2.symm)
  rw [heq]

end LJ.Pack
