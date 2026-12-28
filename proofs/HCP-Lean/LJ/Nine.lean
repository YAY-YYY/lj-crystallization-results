import LJ.Bill
import LJ.Temperature

/-! Verification of the corner tests, including the π and square-root bounds. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

open Theta
variable {m h d t k : ℕ} {P : Plane} {B : Box} {p : Plan}

theorem corner_ok (w : Rule P (shape m) (tailC m)) (hl : 0 < h) (hh : h ≤ G)
    (hd : 0 < d) (b : cornerOK m p t k h d = true) :
    scaled m h d ≤ planeVal p t k h d := by
  simp only [cornerOK,Bool.and_eq_true,decide_eq_true_eq] at b
  have hp : 0 < (h:ℝ) := by positivity
  have dp : 0 < (d:ℝ)/G := div_pos (by positivity) gp
  have z : 0 ≤ (major p t k h d:ℝ) := by exact_mod_cast b.1
  have z' : ((3141593:ℝ)*capHeat m h)^2*G ≤ (major p t k h d:ℝ)^2*d := by exact_mod_cast b.2
  have e : 3141593*(capHeat m h:ℝ) ≤ (major p t k h d:ℝ)*√(d/G) := by
    apply le_of_sq_le_sq _ (mul_nonneg z (sqrt_nonneg _))
    rw [mul_pow (major p t k h d:ℝ),sq_sqrt dp.le,← mul_div_assoc,le_div_iff₀ gp]
    exact z'
  have q : π*(G:ℝ) ≤ 3141593 := by norm_num [G]; linarith [pi_lt_d6]
  have e' := mul_le_mul q (temperature m hl hh) (mul_nonneg sp.le (temp_pos w hp)) (by norm_num)
  rw [← major_eq,scaled,bill,← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.2 dp)]
  linarith only [e'.trans e]

def active (B : Box) (p : Plan) (x : ℝ) (k : ℕ) :=
  (k = p.k ∧ (B.dl:ℝ) ≤ x ∧ x ≤ p.dc) ∨ (k = p.k' ∧ (p.dc:ℝ) ≤ x ∧ x ≤ B.dr)

theorem row_ok (w : Rule P (shape m) (tailC m)) (hl : 0 < h) (hh : h ≤ G)
    (lo : 0 < B.dl) (lr : B.dl ≤ p.dc) (rr : p.dc ≤ B.dr)
    {x : ℝ} (s : active B p x k) (b : rowOK m B p t h = true) :
    scaled m h x ≤ planeVal p t k h x := by
  simp only [rowOK,Bool.and_eq_true] at b
  have c := corner_ok w hl hh lo b.1.1
  have f := corner_ok w hl hh (lo.trans_le lr) b.1.2
  have e := corner_ok w hl hh ((lo.trans_le lr).trans_le rr) b.2
  rcases s with (⟨rfl,L,R⟩|⟨rfl,L,R⟩)
  · exact between_d w (by positivity) p t _ (by exact_mod_cast lo) L R c f
  · rw [show planeVal p t p.k h p.dc = planeVal p t p.k' h p.dc by simp [planeVal]] at f
    exact between_d w (by positivity) p t _ (by exact_mod_cast lo.trans_le lr) L R f e

theorem major_bound {v : R6} {h u w : ℝ} (r : Rule P (shape m) (tailC m))
    (a : Valid v h u w) (i : Inside B v) (ok : majorOK m B p = true) :
    0 < d4 B.l B.r ∧ 0 < gap4 B ∧
    ∃ t k, (t = p.t ∨ t = p.t') ∧ (k = p.k ∨ k = p.k') ∧
      scaled m h (delta v) ≤ planeVal p t k h (delta v) := by
  simp only [majorOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd,hg⟩,dl⟩,dc⟩,dr⟩,hc⟩,hr⟩,L⟩,M⟩,R⟩ := ok
  have d := i.delta a
  obtain ⟨k,s,sk⟩ : ∃ k, active B p (delta v) k ∧ (k = p.k ∨ k = p.k') := by
    rcases le_total (delta v) (p.dc:ℝ) with c|c
    · exact ⟨_,.inl ⟨rfl,d.1,c⟩,.inl rfl⟩
    · exact ⟨_,.inr ⟨rfl,c,d.2⟩,.inr rfl⟩
  have h1 : 145924 ≤ B.hl := le_max_left _ _
  have h2 : B.hr p ≤ G := min_le_left _ _
  have hu : 0 < B.hl := by omega
  have hu' : (145924:ℝ) ≤ B.hl := by exact_mod_cast h1
  have hu'' : (145924:ℝ) ≤ p.hc := by exact_mod_cast h1.trans hc
  have l := row_ok r hu (hc.trans (hr.trans h2)) dl dc dr s L
  have c := row_ok r (hu.trans_le hc) (hr.trans h2) dl dc dr s M
  have e := row_ok r ((hu.trans_le hc).trans_le hr) h2 dl dc dr s R
  refine ⟨hd,hg,?_⟩
  rcases le_total h (p.hc:ℝ) with t|t
  · exact ⟨_,k,.inl rfl,sk,between_h r a.delta_pos p _ _ hu' (i.heightLower a) t l c⟩
  · rw [show planeVal p p.t k p.hc (delta v) = planeVal p p.t' k p.hc (delta v)
      by simp [planeVal]] at c
    exact ⟨_,k,.inr rfl,sk,between_h r a.delta_pos p _ _ hu'' t (i.heightUpper a p) c e⟩

end LJ.Screen
end
