import LJ.Digits

/-! Kronecker substitution with a compositional bound on total coefficient variation. -/
namespace LJ.Pack
open Finset

structure Cfg where
  b : ℕ
  m : ℕ

abbrev Index := ℕ × ℕ × ℕ
abbrev Point := ℝ × ℝ × ℝ

def slot (e : Cfg) (a : Index) : ℕ := a.1 + e.m*(a.2.1 + e.m*a.2.2)
noncomputable def value (t : Point) (a : Index) : ℝ :=
  t.1 ^ a.1 * t.2.1 ^ a.2.1 * t.2.2 ^ a.2.2

structure P where
  code : ℤ
  mass : ℤ
  deg : Index

def int (c : ℤ) : P := ⟨c, |c|, (0,0,0)⟩
def mono (e : Cfg) (a : Index) : P := ⟨↑(radix e.b ^ slot e a), 1, a⟩
def X (e : Cfg) := mono e (1,0,0)
def Y (e : Cfg) := mono e (0,1,0)
def Z (e : Cfg) := mono e (0,0,1)

def P.add (p q : P) : P := ⟨p.code+q.code, p.mass+q.mass, p.deg ⊔ q.deg⟩
def P.neg (p : P) : P := ⟨-p.code,p.mass,p.deg⟩
def P.mul (p q : P) : P := ⟨p.code*q.code, p.mass*q.mass, p.deg+q.deg⟩

instance : Add P := ⟨P.add⟩
instance : Neg P := ⟨P.neg⟩
instance : Sub P := ⟨fun p q => p + -q⟩
instance : Mul P := ⟨P.mul⟩
instance (n : ℕ) : OfNat P n := ⟨int n⟩

def Rep (e : Cfg) (t : Point) (p : P) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℤ) (a : ι → Index),
    (∀ i, a i ≤ p.deg) ∧ (∑ i, |w i|) ≤ p.mass ∧
    p.code = ∑ i, w i * (radix e.b : ℤ)^(slot e (a i)) ∧
    r = ∑ i, (w i : ℝ) * value t (a i)

variable {e : Cfg} {t : Point} {p q : P} {r s : ℝ}

theorem Rep.congr (h : Rep e t p r) (eq : r = s) : Rep e t p s := eq ▸ h

theorem rep_int (c : ℤ) : Rep e t (int c) (↑c) := by
  refine ⟨Unit, inferInstance, fun _ => c, fun _ => (0,0,0), fun _ => le_rfl, ?_, ?_, ?_⟩
  all_goals simp [int,slot,value]

theorem rep_num (n : ℕ) [n.AtLeastTwo] :
    Rep e t (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact (rep_int (n:ℤ)).congr (by rw [Int.cast_natCast]; rfl)

theorem rep_one : Rep e t 1 1 := (rep_int 1).congr (by norm_num)
theorem rep_zero : Rep e t 0 0 := (rep_int 0).congr (by norm_num)

theorem rep_mono (a : Index) : Rep e t (mono e a) (value t a) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => a, fun _ => le_rfl, ?_, ?_, ?_⟩
  all_goals simp [mono]

theorem rep_X : Rep e t (X e) t.1 := (rep_mono _).congr (by simp [value])
theorem rep_Y : Rep e t (Y e) t.2.1 := (rep_mono _).congr (by simp [value])
theorem rep_Z : Rep e t (Z e) t.2.2 := (rep_mono _).congr (by simp [value])

theorem Rep.add (hp : Rep e t p r) (hq : Rep e t q s) : Rep e t (p+q) (r+s) := by
  obtain ⟨ι, fi, w, a, ha, hw, hc, hv⟩ := hp
  obtain ⟨κ, fk, u, b, hb, hu, hd, hz⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim w u, Sum.elim a b, ?_, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact le_trans (ha i) le_sup_left
    · exact le_trans (hb j) le_sup_right
  · rw [Fintype.sum_sum_type]
    exact add_le_add hw hu
  · change p.code + q.code = _
    rw [Fintype.sum_sum_type, hc, hd]; rfl
  · rw [Fintype.sum_sum_type, hv, hz]; rfl

theorem Rep.neg (hp : Rep e t p r) : Rep e t (-p) (-r) := by
  obtain ⟨ι, fi, w, a, ha, hw, hc, hv⟩ := hp
  refine ⟨ι, fi, fun i => -w i, a, ha, ?_, ?_, ?_⟩
  · simp only [abs_neg]; exact hw
  · change -p.code = _
    simp only [hc,neg_mul,sum_neg_distrib]
  · simp only [hv,Int.cast_neg,neg_mul,sum_neg_distrib]

theorem Rep.sub (hp : Rep e t p r) (hq : Rep e t q s) : Rep e t (p-q) (r-s) :=
  (hp.add hq.neg).congr (sub_eq_add_neg _ _).symm

theorem Rep.mul (hp : Rep e t p r) (hq : Rep e t q s) : Rep e t (p*q) (r*s) := by
  obtain ⟨ι, fi, w, a, ha, hw, hc, hv⟩ := hp
  obtain ⟨κ, fk, u, b, hb, hu, hd, hz⟩ := hq
  refine ⟨ι × κ, inferInstance, fun i => w i.1 * u i.2, fun i => a i.1 + b i.2,
    fun i => ⟨Nat.add_le_add (ha i.1).1 (hb i.2).1, Nat.add_le_add (ha i.1).2.1 (hb i.2).2.1, Nat.add_le_add (ha i.1).2.2 (hb i.2).2.2⟩, ?_, ?_, ?_⟩
  · have hn : 0 ≤ ∑ i, |w i| := sum_nonneg fun _ _ => abs_nonneg _
    have hm : 0 ≤ ∑ i, |u i| := sum_nonneg fun _ _ => abs_nonneg _
    refine le_trans ?_ (mul_le_mul hw hu hm (hn.trans hw))
    simp only [Fintype.sum_prod_type,abs_mul,sum_mul_sum,le_refl]
  · change p.code*q.code = _
    simp only [hc,hd,Fintype.sum_prod_type,sum_mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [show slot e (a i + b j) = slot e (a i) + slot e (b j) by
      simp only [slot,Prod.fst_add,Prod.snd_add]; ring,pow_add]
    ring
  · simp only [hv,hz,Fintype.sum_prod_type,sum_mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    simp only [Int.cast_mul,value,Prod.fst_add,Prod.snd_add,pow_add]
    ring

/-- Signed powers reduced to a single natural power. -/
def fastPow (a : ℤ) (n : ℕ) : ℤ :=
  let d := (↑(a.natAbs^n):ℤ)
  if a < 0 then (if n%2 = 0 then d else -d) else d

theorem fastPow_spec (a : ℤ) (n : ℕ) : fastPow a n = a^n := by
  simp only [fastPow,Nat.cast_pow,Int.natCast_natAbs]
  split
  · rename_i h
    rw [abs_of_neg h]
    split
    · rename_i hn; exact (Nat.even_iff.mpr hn).neg_pow _
    · rename_i hn
      rw [(Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp hn)).neg_pow, neg_neg]
  · rename_i h; rw [abs_of_nonneg (le_of_not_gt h)]

def P.exp (p : P) (n : ℕ) : P :=
  ⟨fastPow p.code n, fastPow p.mass n, p.deg.1*n,p.deg.2.1*n,p.deg.2.2*n⟩

instance : Pow P ℕ := ⟨P.exp⟩

theorem Rep.pow (hp : Rep e t p r) (n : ℕ) : Rep e t (p^n) (r^n) := by
  induction n with
  | zero =>
    have he : p^(0:ℕ) = 1 := by
      change P.exp p 0 = int 1
      simp [P.exp,fastPow_spec,int]
    rw [he,pow_zero]; exact rep_one
  | succ n ih =>
    have he : p^(n+1) = p^n*p := by
      change P.exp p (n+1) = P.mul (P.exp p n) p
      simp [P.exp,fastPow_spec,P.mul,pow_succ,mul_add]
      rfl
    rw [he,pow_succ]
    exact ih.mul hp

end LJ.Pack
