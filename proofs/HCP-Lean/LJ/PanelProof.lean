import LJ.Secant

/-! Summing signed lower supports without rounding any coefficient upwards. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

def act (a : Nat6) (v : R6) :=
  (a.x:ℝ)*v.x+(a.y:ℝ)*v.y+(a.j:ℝ)*v.j+(a.m:ℝ)*v.m+(a.n:ℝ)*v.n+(a.d:ℝ)*v.d
def len (t : Term) (v : R6) := act t.1 v - act t.2 v
def sumV (ts : List Term) (v : R6) := (ts.map fun t => V (len t v/G)).sum

def Hold.raw (a : Hold) (v : R6) :=
  (G:ℝ)*a.up-a.dn+act a.p v-act a.n v

theorem dot_eq (a b : Nat6) : dot a b =
    a.x*b.x+a.y*b.y+a.j*b.j+a.m*b.m+a.n*b.n+a.d*b.d := rfl

theorem act_add (a b : Nat6) (v : R6) : act (add a b) v = act a v + act b v := by
  change act ⟨a.x+b.x,a.y+b.y,a.j+b.j,a.m+b.m,a.n+b.n,a.d+b.d⟩ v = _
  unfold act
  push_cast
  ring

theorem act_mul (c : ℕ) (a : Nat6) (v : R6) : act (mul c a) v = (c:ℝ)*act a v := by
  change act ⟨c*a.x,c*a.y,c*a.j,c*a.m,c*a.n,c*a.d⟩ v = _
  unfold act
  push_cast
  ring

variable {B : Box} {v : R6}

theorem Inside.dot (i : Inside B v) (a : Nat6) :
    Within (dot a B.l) (dot a B.r) (act a v) := by
  simp only [Within,dot_eq,Nat.cast_add,Nat.cast_mul,act]
  obtain ⟨⟨lx,rx⟩,⟨ly,ry⟩,⟨lj,rj⟩,⟨lm,rm⟩,⟨ln,rn⟩,⟨ld,rd⟩⟩ := i
  constructor <;> gcongr

def lo (B : Box) (t : Term) := max 760384 (dot t.1 B.l-dot t.2 B.r)
def hi (B : Box) (t : Term) := dot t.1 B.r-dot t.2 B.l

theorem Inside.interval (i : Inside B v) {t : Term} (s : 760384 ≤ len t v) :
    Within (lo B t) (hi B t) (len t v) := by
  obtain ⟨al,ar⟩ := i.dot t.1
  obtain ⟨bl,br⟩ := i.dot t.2
  unfold lo hi Within
  rw [Nat.cast_max,cast_tsub,cast_tsub,Nat.cast_ofNat]
  refine ⟨max_le s (max_le ?_ (by linarith)),le_max_of_le_left ?_⟩
  · unfold len; linarith
  · unfold len; linarith

theorem mix_raw (a b : Hold) : (mix a b).raw v = a.raw v + b.raw v := by
  change (Hold.mk (a.up+b.up) (a.dn+b.dn) (add a.p b.p) (add a.n b.n)).raw v = _
  simp only [Hold.raw,act_add,Nat.cast_add]
  ring

private theorem min_eq (a b : ℕ) : (bif Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h,min_eq_left h]; rfl
  · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h),min_eq_right (le_of_not_ge h)]; rfl

theorem raw_charge (B : Box) (t : Term) :
    (charge B.l B.r t.1 t.2).raw v = floorLine (lo B t) (hi B t) (len t v) := by
  let l := lo B t
  let r := hi B t
  let k := rate l r
  change (Hold.mk (bif Nat.ble (phi l) (phi r) then phi l else phi r)
    (k*l) (mul k t.1) (mul k t.2)).raw v = floorLine l r (len t v)
  rw [min_eq]
  simp only [Hold.raw,act_mul,Nat.cast_mul,floorLine,len,k]
  ring

theorem fold_le (i : Inside B v) (ts : List Term) (s : ∀ t ∈ ts, 760384 ≤ len t v) :
    (panel B ts).raw v ≤ (S:ℝ)*G*(sumV ts v+3*ts.length) := by
  induction ts with
  | nil => simp [panel,empty,Hold.raw,act,sumV]
  | cons t ts ih =>
    change (mix (charge B.l B.r t.1 t.2) (panel B ts)).raw v ≤ _
    rw [mix_raw,raw_charge]
    have hl : 0 < lo B t := lt_of_lt_of_le (by norm_num : 0 < 760384) (le_max_left _ _)
    have a := floorLine_le hl (i.interval (s t (by simp)))
    have b := ih (fun u hu => s u (List.mem_cons_of_mem _ hu))
    simp only [sumV,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at b ⊢
    linarith only [a,b]

theorem panel_le (i : Inside B v) (s : ∀ t ∈ rows, 760384 ≤ len t v) :
    (panel B rows).line.atV v ≤ (H:ℝ)*sumV rows v := by
  have b := fold_le i rows s
  have hl : rows.length = 246 := by decide +kernel
  rw [hl] at b
  have e (a : Hold) : a.line.atV v =
      16*(G:ℝ)^2*(a.raw v-(G:ℝ)*738*S) := by
    unfold Hold.line
    rw [Lin.at_times]
    unfold Lin.atV Hold.raw act
    push_cast
    ring
  rw [e]
  unfold H
  push_cast at b ⊢
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (G:ℝ))]

end LJ.Screen
end
