import LJ.TightBox

/-! All real points survive pruning, and follow at least one branch of every split. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

theorem Within.le {a b : ℕ} {t : ℝ} (i : Within a b t) : a ≤ b := by
  exact_mod_cast i.1.trans i.2

variable {B : Box} {v : R6} {h u w : ℝ} {m : ℕ}

private theorem prune {a b c d e f j : ℕ} {X D S T : ℝ}
    (h1 : 0 ≤ S) (h2 : 0 ≤ T) (h3 : S*D ≤ 2*X*T)
    (h4 : (a:ℝ)+b-c ≤ S) (h5 : (d:ℝ) ≤ D) (h6 : X ≤ e) (h7 : T ≤ (f:ℝ)-j) :
    (a+b-c)*d ≤ 2*e*(f-j) := by
  have hl : ((a+b-c:ℕ):ℝ) ≤ S := by rw [cast_tsub,Nat.cast_add]; exact max_le h4 h1
  have hr : T ≤ ((f-j:ℕ):ℝ) := by rw [cast_tsub]; exact le_max_of_le_left h7
  have z := (mul_le_mul hl h5 (by positivity) h1).trans
    (h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left h6 (by norm_num : (0:ℝ) ≤ 2))
      hr h2 (by positivity)))
  exact_mod_cast z

theorem Inside.alive (i : Inside B v) (a : Valid v h u w) : dead B ≠ true := by
  have he := a.distances
  have sx : 0 ≤ v.x+v.j-v.m := by linarith [he.2.1]
  have sy : 0 ≤ v.y+v.j-v.n := by linarith [he.2.2.2.1]
  have hx : B.l.m ≤ B.r.x+B.r.j := by
    exact_mod_cast (show (B.l.m:ℝ) ≤ (B.r.x:ℝ)+B.r.j by linarith [i.m.1,i.x.2,i.j.2])
  have hy : B.l.n ≤ B.r.y+B.r.j := by
    exact_mod_cast (show (B.l.n:ℝ) ≤ (B.r.y:ℝ)+B.r.j by linarith [i.n.1,i.y.2,i.j.2])
  have ar : 0 < area4 v := a.signs.2.2.2.2.2.2.2.2
  have z1 : (v.x+v.j-v.m)*v.d ≤ 2*v.x*(v.y+v.j-v.n) := by
    rw [a.ex,a.ey]
    unfold area4 at ar
    nlinarith [mul_nonneg ar.le a.wp]
  have z2 : (v.y+v.j-v.n)*v.d ≤ 2*v.y*(v.x+v.j-v.m) := by
    rw [a.ex,a.ey]
    unfold area4 at ar
    nlinarith [mul_nonneg ar.le a.up]
  simp only [dead,ne_eq,decide_eq_true_eq,not_or,not_lt]
  refine ⟨i.x.le,i.y.le,i.j.le,i.m.le,i.n.le,i.d.le,hx,hy,?_,?_⟩
  · refine prune sx sy z1 ?_ i.d.1 i.x.2 ?_
    · linarith [i.x.1,i.j.1,i.m.2]
    · push_cast; linarith [i.y.2,i.j.2,i.n.1]
  · refine prune sy sx z2 ?_ i.d.1 i.y.2 ?_
    · linarith [i.y.1,i.j.1,i.n.2]
    · push_cast; linarith [i.x.2,i.j.2,i.m.1]

theorem Inside.split (i : Inside B v) (a : Axis) :
    Inside (half B a).1 v ∨ Inside (half B a).2 v := by
  cases a with
  | x =>
    rcases le_total v.x (↑((B.l.x+B.r.x)/2:ℕ):ℝ) with h|h
    · exact .inl ⟨⟨i.x.1,h⟩,i.y,i.j,i.m,i.n,i.d⟩
    · exact .inr ⟨⟨h,i.x.2⟩,i.y,i.j,i.m,i.n,i.d⟩
  | y =>
    rcases le_total v.y (↑((B.l.y+B.r.y)/2:ℕ):ℝ) with h|h
    · exact .inl ⟨i.x,⟨i.y.1,h⟩,i.j,i.m,i.n,i.d⟩
    · exact .inr ⟨i.x,⟨h,i.y.2⟩,i.j,i.m,i.n,i.d⟩
  | j =>
    rcases le_total v.j (↑((B.l.j+B.r.j)/2:ℕ):ℝ) with h|h
    · exact .inl ⟨i.x,i.y,⟨i.j.1,h⟩,i.m,i.n,i.d⟩
    · exact .inr ⟨i.x,i.y,⟨h,i.j.2⟩,i.m,i.n,i.d⟩
  | m =>
    rcases le_total v.m (↑((B.l.m+B.r.m)/2:ℕ):ℝ) with h|h
    · exact .inl ⟨i.x,i.y,i.j,⟨i.m.1,h⟩,i.n,i.d⟩
    · exact .inr ⟨i.x,i.y,i.j,⟨h,i.m.2⟩,i.n,i.d⟩
  | n =>
    rcases le_total v.n (↑((B.l.n+B.r.n)/2:ℕ):ℝ) with h|h
    · exact .inl ⟨i.x,i.y,i.j,i.m,⟨i.n.1,h⟩,i.d⟩
    · exact .inr ⟨i.x,i.y,i.j,i.m,⟨h,i.n.2⟩,i.d⟩
  | d =>
    rcases le_total v.d (↑((B.l.d+B.r.d)/2:ℕ):ℝ) with h|h
    · exact .inl ⟨i.x,i.y,i.j,i.m,i.n,⟨i.d.1,h⟩⟩
    · exact .inr ⟨i.x,i.y,i.j,i.m,i.n,⟨h,i.d.2⟩⟩

structure Positive (B : Box) : Prop where
  x : 0 < B.l.x
  y : 0 < B.l.y
  j : 0 < B.l.j
  m : 0 < B.l.m
  n : 0 < B.l.n

theorem Positive.tight (z : Positive B) : Positive (narrow B) :=
  ⟨lt_of_lt_of_le z.x (le_max_left _ _),lt_of_lt_of_le z.y (le_max_left _ _),z.j,
    lt_of_lt_of_le z.m (le_max_left _ _),lt_of_lt_of_le z.n (le_max_left _ _)⟩

theorem Positive.child (z : Positive B) (i : Inside B v) (ax : Axis) :
    Positive (half B ax).1 ∧ Positive (half B ax).2 := by
  cases ax with
  | x =>
    have hz : 0 < (B.l.x+B.r.x)/2 := by
      have := z.x
      have := i.x.le
      omega
    exact ⟨⟨z.x,z.y,z.j,z.m,z.n⟩,⟨hz,z.y,z.j,z.m,z.n⟩⟩
  | y =>
    have hz : 0 < (B.l.y+B.r.y)/2 := by
      have := z.y
      have := i.y.le
      omega
    exact ⟨⟨z.x,z.y,z.j,z.m,z.n⟩,⟨z.x,hz,z.j,z.m,z.n⟩⟩
  | j =>
    have hz : 0 < (B.l.j+B.r.j)/2 := by
      have := z.j
      have := i.j.le
      omega
    exact ⟨⟨z.x,z.y,z.j,z.m,z.n⟩,⟨z.x,z.y,hz,z.m,z.n⟩⟩
  | m =>
    have hz : 0 < (B.l.m+B.r.m)/2 := by
      have := z.m
      have := i.m.le
      omega
    exact ⟨⟨z.x,z.y,z.j,z.m,z.n⟩,⟨z.x,z.y,z.j,hz,z.n⟩⟩
  | n =>
    have hz : 0 < (B.l.n+B.r.n)/2 := by
      have := z.n
      have := i.n.le
      omega
    exact ⟨⟨z.x,z.y,z.j,z.m,z.n⟩,⟨z.x,z.y,z.j,z.m,hz⟩⟩
  | d =>
    exact ⟨⟨z.x,z.y,z.j,z.m,z.n⟩,⟨z.x,z.y,z.j,z.m,z.n⟩⟩

theorem checked_positive (t : Tree) (a : Valid v h u w) (i : Inside B v)
    (z : Positive B) (b : check m t B = true) :
    ∃ B' p, Inside B' v ∧ Positive B' ∧ leaf m B' p = true := by
  induction t generalizing B with
  | out => exact False.elim ((i.tight a).alive a b)
  | test p => exact ⟨_,p,i.tight a,z.tight,b⟩
  | split ax s t l r =>
    change (check m s (half (narrow B) ax).1 && check m t (half (narrow B) ax).2) = true at b
    rw [Bool.and_eq_true] at b
    have g := z.tight.child (i.tight a) ax
    exact ((i.tight a).split ax).elim (fun j => l j g.1 b.1) (fun j => r j g.2 b.2)

theorem Certified.locate {B : Box} (c : Certified m B) (a : Valid v h u w) (i : Inside B v) (z : Positive B) :
    ∃ B' p, Inside B' v ∧ Positive B' ∧ leaf m B' p = true := by
  induction c with
  | checked B t b => exact checked_positive t a i z b
  | glue ax e _ _ l r =>
    have b := (i.tight a).split ax
    have g := z.tight.child (i.tight a) ax
    rw [e] at b g
    exact b.elim (fun j => l j g.1) (fun j => r j g.2)

end LJ.Screen
end
