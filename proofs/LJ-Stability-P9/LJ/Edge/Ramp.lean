import LJ.Edge.RampAffine

/-! A single pass through the overlapping linear pieces. Domain endpoints
and crossed knots are all tested. The sortedness check is independent. -/
namespace LJ.Edge.Ramp

/-- u and v are the endpoints in the common grid k X x. In equality mode v
is excluded, which matters for a jump at the first knot. -/
def walk (eq : Bool) (k : ℕ) (c m : ℤ) (n : ℕ) : List Knot → Knot → ℕ → ℕ → Bool
  | [], _, u, v => exterior eq k c m u v
  | q::qs, p, u, v =>
    let right := k*q.1
    if Nat.ble right u then walk eq k c m n qs q u v
    else
      let left := k*p.1
      if Nat.blt v left || (eq && v == left) then exterior eq k c m u v
      else
        (if u < left then exterior eq k c m u left else true) &&
        secant eq p q k c m n (max u left) (min v right) &&
        (if v < right then true else if eq && v == right then true
          else walk eq k c m n qs q right v)

/-- Skip eight knots at a time while the last is left of the query. -/
def seek (eq : Bool) (k : ℕ) (c m : ℤ) (n : ℕ) : List Knot → Knot → ℕ → ℕ → Bool
  | ps@(_::_::_::_::_::_::_::q::qs), p,u,v =>
    if Nat.ble (k*q.1) u then seek eq k c m n qs q u v
    else walk eq k c m n ps p u v
  | ps,p,u,v => walk eq k c m n ps p u v

def scan (eq : Bool) (ps : List Knot) (l h k : ℕ) (c m : ℤ) (n : ℕ) :=
  match ps with
  | [] => exterior eq k c m (X*l) (X*h)
  | p::qs => seek eq k c m n qs p (X*l) (X*h)

/-- Certify (c + m x) / n ≤ R.val x on [l/k,h/k]. Use ready once for each ramp. -/
def line (R : Ramp) (l h k : ℕ) (c m : ℤ) (n : ℕ) : Bool :=
  0 < k && 0 < n && ((c == 0 && m == 0) || scan false R.knots l h k c m n)

/-- Certify R.val x = (c + m x) / n on [l/k,h/k), including zero over
several segments or across a boundary of the support. -/
def exactLine (R : Ramp) (l h k : ℕ) (c m : ℤ) (n : ℕ) : Bool :=
  0 < k && 0 < n && (Nat.ble h l || scan true R.knots l h k c m n)

variable {eq : Bool} {R : Ramp} {l h k n u v : ℕ} {x : ℝ}
  {c m : ℤ} {p : Knot} {qs : List Knot}

theorem walk_sound (hk : 0 < k) (hn : 0 < n) (hr : ordered (p::qs) = true)
    (he : walk eq k c m n qs p u v = true)
    (hu : u ≤ grid k x) (hv : grid k x ≤ v) (ht : eq = true → grid k x < v) :
    Rel eq (affine c m n x) (eval x (p::qs)) := by
  induction qs generalizing p u with
  | nil => exact exterior_sound hk hn he hu hv
  | cons q qs ih =>
    obtain ⟨hpq,hr'⟩ := ordered_pair.mp hr
    simp only [walk,Nat.ble_eq] at he
    by_cases hqu : k*q.1 ≤ u
    · rw [if_pos hqu] at he
      have hq := (le_grid hk).mp ((Nat.cast_le.mpr hqu).trans hu)
      rw [eval_next hpq hq]
      exact ih hr' he hu
    rw [if_neg hqu] at he
    by_cases hvp : (Nat.blt v (k*p.1) || (eq && v == k*p.1)) = true
    · rw [if_pos hvp] at he
      have hp : X*x < (p.1:ℝ) := by
        apply (grid_lt hk).mp
        simp only [Bool.or_eq_true,Nat.blt_eq,Bool.and_eq_true,beq_iff_eq] at hvp
        rcases hvp with hlt|⟨heq,hv'⟩
        · exact hv.trans_lt (Nat.cast_lt.mpr hlt)
        · rw [← hv']
          exact ht heq
      rw [eval_pair,if_pos hp]
      exact exterior_sound hk hn he hu hv
    rw [if_neg hvp,Bool.and_eq_true,Bool.and_eq_true] at he
    obtain ⟨⟨hl,hm⟩,hh⟩ := he
    rw [eval_pair]
    by_cases hxp : X*x < (p.1:ℝ)
    · have hl' := (grid_lt hk).mpr hxp
      have hup : u < k*p.1 := Nat.cast_lt.mp (hu.trans_lt hl')
      rw [if_pos hup] at hl
      rw [if_pos hxp]
      exact exterior_sound hk hn hl hu hl'.le
    rw [if_neg hxp]
    by_cases hxq : X*x < (q.1:ℝ)
    · rw [if_pos hxq]
      apply secant_sound hpq hk hn hm
      · rw [Nat.cast_max]
        exact max_le hu ((le_grid hk).mpr (le_of_not_gt hxp))
      · rw [Nat.cast_min]
        exact le_min hv ((grid_lt hk).mpr hxq).le
    · have hq := (le_grid hk).mpr (le_of_not_gt hxq)
      have hqv : k*q.1 ≤ v := Nat.cast_le.mp (hq.trans hv)
      have hne : ¬(eq && v == k*q.1) = true := by
        simp only [Bool.and_eq_true,beq_iff_eq]
        rintro ⟨heq,hv'⟩
        have hv'' := ht heq
        rw [hv'] at hv''
        exact (not_lt_of_ge hq) hv''
      rw [if_neg (not_lt.mpr hqv),if_neg hne] at hh
      rw [if_neg hxq]
      exact ih hr' hh hq

theorem seek_sound (hk : 0 < k) (hn : 0 < n) (hr : ordered (p::qs) = true)
    (he : seek eq k c m n qs p u v = true)
    (hu : u ≤ grid k x) (hv : grid k x ≤ v) (ht : eq = true → grid k x < v) :
    Rel eq (affine c m n x) (eval x (p::qs)) := by
  induction qs,p,u,v using seek.induct k with
  | case1 a b d e f g i q qs p u v hq ih =>
    rw [seek,if_pos hq] at he
    have hx := (le_grid hk).mp ((Nat.cast_le.mpr (Nat.ble_eq.mp hq)).trans hu)
    obtain ⟨hr',he'⟩ := skip (pre:=[p,a,b,d,e,f,g,i]) (p:=q) (qs:=qs) hr hx
    exact he'.symm ▸ ih hr' he hu hv ht
  | case2 _ _ _ _ _ _ _ _ _ _ _ _ hq =>
    rw [seek,if_neg hq] at he
    exact walk_sound hk hn hr he hu hv ht
  | case3 qs p u v hq =>
    rw [seek.eq_2 _ _ _ _ _ _ _ _ _ hq] at he
    exact walk_sound hk hn hr he hu hv ht

theorem scan_sound {ps : List Knot} (hk : 0 < k) (hn : 0 < n)
    (hr : ordered ps = true) (he : scan eq ps l h k c m n = true)
    (hl : (l:ℝ)/k ≤ x) (hh : x ≤ (h:ℝ)/k) (ht : eq = true → x < (h:ℝ)/k) :
    Rel eq (affine c m n x) (eval x ps) := by
  have hx : grid k x = X*(x*k) := by unfold grid; ring
  have hu : (↑(X*l:ℕ):ℝ) ≤ grid k x := by
    rw [hx,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (Nat.cast_pos.mpr hk)).mp hl) X_pos.le
  have hv : grid k x ≤ (X*h:ℕ) := by
    rw [hx,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (Nat.cast_pos.mpr hk)).mp hh) X_pos.le
  have ht' : eq = true → grid k x < (X*h:ℕ) := by
    intro heq
    rw [hx,Nat.cast_mul]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ (Nat.cast_pos.mpr hk)).mp (ht heq)) X_pos
  cases ps with
  | nil => exact exterior_sound hk hn he hu hv
  | cons p qs => exact seek_sound hk hn hr he hu hv ht'

theorem line_sound (hr : R.ready = true) (he : R.line l h k c m n = true) :
    0 < k ∧ 0 < n ∧ ∀ x ∈ Set.Icc ((l:ℝ)/k) ((h:ℝ)/k),
      ((c:ℝ)+m*x)/n ≤ R.val x := by
  simp only [line,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at he
  obtain ⟨⟨hk,hn⟩,hs⟩ := he
  refine ⟨hk,hn,?_⟩
  intro x hx
  rcases hs with ⟨rfl,rfl⟩|hs
  · simpa using val_nonneg R x
  · exact (scan_sound hk hn hr hs hx.1 hx.2 (by simp)).1

theorem line_le (hr : R.ready = true) (he : R.line l h k c m n = true)
    (hl : (l:ℝ)/k ≤ x) (hh : x ≤ (h:ℝ)/k) :
    ((c:ℝ)+m*x)/n ≤ R.val x := (line_sound hr he).2.2 x ⟨hl,hh⟩

theorem exactLine_sound (hr : R.ready = true) (he : R.exactLine l h k c m n = true) :
    0 < k ∧ 0 < n ∧ ∀ x ∈ Set.Ico ((l:ℝ)/k) ((h:ℝ)/k),
      R.val x = ((c:ℝ)+m*x)/n := by
  simp only [exactLine,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Nat.ble_eq] at he
  obtain ⟨⟨hk,hn⟩,hs⟩ := he
  refine ⟨hk,hn,?_⟩
  intro x hx
  rcases hs with hle|hs
  · exact ((not_lt_of_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle)
      (Nat.cast_nonneg k : (0:ℝ) ≤ k))) (hx.1.trans_lt hx.2)).elim
  · have ht := scan_sound hk hn hr hs hx.1 hx.2.le (fun _ => hx.2)
    exact le_antisymm (ht.2 rfl) ht.1

theorem exactLine_eq (hr : R.ready = true) (he : R.exactLine l h k c m n = true)
    (hl : (l:ℝ)/k ≤ x) (hh : x < (h:ℝ)/k) :
    R.val x = ((c:ℝ)+m*x)/n := (exactLine_sound hr he).2.2 x ⟨hl,hh⟩

end LJ.Edge.Ramp
