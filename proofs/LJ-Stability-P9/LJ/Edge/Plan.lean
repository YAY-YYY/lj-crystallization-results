import LJ.Edge.Supply

/-! A leaf can spend at most one lower bound per edge and price row.
Skipping entries only deletes nonnegative terms. -/
namespace LJ.Edge
open Tensor Pack

abbrev Discount := Offer → ℝ

noncomputable def Offer.budget (g : Discount) (o : Offer) : Budget :=
  ⟨fun x y z => 10^30 * o.payment x y z,
   fun x => 10^30 * o.ramp.val (x^2) * (cost o.α o.β x - g o)⟩

noncomputable def book (g : Discount) (os : List Offer) :=
  Budget.combine (os.map (Offer.budget g))

theorem book_pos (g : Discount) (os : List Offer) : Positive (book g os) := by
  intro x y z
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    exact add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^30) (o.payment_pos _ _ _)) ih

theorem book_symm (g : Discount) (os : List Offer) (x y z : ℝ) :
    (book g os).side x y z = (book g os).side x z y := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    change 10^30*o.payment x y z + (book g os).side x y z =
      10^30*o.payment x z y + (book g os).side x z y
    rw [ih,Offer.payment,Offer.payment,price_symm o.α o.β x y z]

structure Lane where
  axis : ℕ
  offer : Offer

def plan (os : List Offer) : List Lane :=
  os.map (Lane.mk 0) ++ (os.map (Lane.mk 1) ++ os.map (Lane.mk 2))

namespace Lane

def turn (l : Lane) (F : Frame) : Frame :=
  if l.axis = 0 then F else if l.axis = 1 then
    ⟨F.den,fun k => let t := F.atKey k; ⟨t.y,t.z,t.x⟩⟩
  else ⟨F.den,fun k => let t := F.atKey k; ⟨t.z,t.x,t.y⟩⟩

noncomputable def value (l : Lane) (x y z : ℝ) :=
  if l.axis = 0 then 10^30*l.offer.payment x y z else if l.axis = 1 then
    10^30*l.offer.payment y z x else 10^30*l.offer.payment z x y

theorem pos (l : Lane) (x y z : ℝ) : 0 ≤ l.value x y z := by
  unfold value
  split_ifs <;> exact mul_nonneg (by norm_num) (Offer.payment_pos _ _ _ _)

theorem supported {p : Point} (hp : InUnit p) {F : Frame} {l : Lane} {h : Hint} {v : Deal}
    {x y z : ℝ} (hr : l.offer.ramp.ready = true)
    (hc : testDeal l.offer (l.turn F) h v = true)
    (hx : (average hp).val F.X = x^2) (hy : (average hp).val F.Y = y^2)
    (hz : (average hp).val F.Z = z^2) :
    100 * (v.weight.ev p * v.arc.ev p) ≤ l.value x y z := by
  unfold value
  unfold turn at hc
  by_cases he : l.axis = 0
  · rw [if_pos he] at hc ⊢
    exact deal_paid hp hr hc hx hy hz
  rw [if_neg he] at hc ⊢
  by_cases hf : l.axis = 1
  · rw [if_pos hf] at hc ⊢
    exact deal_paid hp hr hc hy hz hx
  rw [if_neg hf] at hc ⊢
  exact deal_paid hp hr hc hz hx hy

end Lane

noncomputable def payments (x y z : ℝ) : List Lane → ℝ
  | [] => 0
  | l :: ls => l.value x y z + payments x y z ls

theorem payments_append (x y z : ℝ) (ls rs : List Lane) :
    payments x y z (ls ++ rs) = payments x y z ls + payments x y z rs := by
  induction ls with
  | nil => simp [payments]
  | cons l ls ih => simp [payments,ih,add_assoc]

theorem plan_eq (g : Discount) (os : List Offer) (x y z : ℝ) :
    payments x y z (plan os) = cycle (book g os) x y z := by
  have hh (i : ℕ) (a b c : ℝ) (he : ∀ o : Offer,
      (Lane.mk i o).value x y z = 10^30 * o.payment a b c) :
      payments x y z (os.map (Lane.mk i)) = (book g os).side a b c := by
    induction os with
    | nil => rfl
    | cons o os ih =>
      rw [List.map_cons,payments,ih,he]
      rfl
  rw [plan,payments_append,payments_append,hh 0 x y z (fun _ => rfl),
    hh 1 y z x (fun _ => rfl),hh 2 z x y (fun _ => rfl),cycle,add_assoc]

theorem payments_pos (ls : List Lane) (x y z : ℝ) : 0 ≤ payments x y z ls := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih => exact add_nonneg (l.pos _ _ _) ih

theorem payments_drop (ls : List Lane) (n : ℕ) (x y z : ℝ) :
    payments x y z (ls.drop n) ≤ payments x y z ls := by
  have h := payments_append x y z (ls.take n) (ls.drop n)
  rw [List.take_append_drop] at h
  rw [h]
  exact le_add_of_nonneg_left (payments_pos _ _ _ _)

structure Claim where
  skip : ℕ
  hint : Hint

def testClaims (F : Frame) : List Claim → Bill → List Lane → Bool
  | [], [], _ => true
  | c::cs, v::vs, ls =>
    match ls.drop c.skip with
    | [] => false
    | l::rs => testDeal l.offer (l.turn F) c.hint v && testClaims F cs vs rs
  | _, _, _ => false

def Ready (ls : List Lane) : Prop := ∀ l ∈ ls, l.offer.ramp.ready = true

theorem claim_sound {F : Frame} {p : Point} {x y z : ℝ}
    (hp : InUnit p) (hx : (average hp).val F.X = x^2) (hy : (average hp).val F.Y = y^2)
    (hz : (average hp).val F.Z = z^2) {cs : List Claim} {vs : Bill} {ls : List Lane}
    (hr : Ready ls) (hc : testClaims F cs vs ls = true) :
    100 * total p vs ≤ payments x y z ls := by
  induction cs generalizing vs ls with
  | nil =>
    cases vs with
    | nil => simpa only [total,mul_zero] using payments_pos ls x y z
    | cons => simp [testClaims] at hc
  | cons c cs ih =>
    cases vs with
    | nil => simp [testClaims] at hc
    | cons v vs =>
      have hu : Ready (ls.drop c.skip) := fun l hl => hr l (List.mem_of_mem_drop hl)
      apply le_trans _ (payments_drop ls c.skip x y z)
      rw [testClaims] at hc
      cases he : ls.drop c.skip with
      | nil => simp [he] at hc
      | cons l rs =>
        simp only [he,Bool.and_eq_true] at hc
        rw [he] at hu
        rw [payments,total,mul_add]
        exact add_le_add (Lane.supported hp (hu _ List.mem_cons_self) hc.1 hx hy hz)
          (ih (fun u hm => hu _ (List.mem_cons_of_mem _ hm)) hc.2)

def check (M : Tri.Mesh) (os : List Offer) (r : Index) (b : Box) (vs : Bill) (cs : List Claim) :=
  let F := frame M r b
  decide (0 < F.den) && testClaims F cs vs (plan os)

theorem funded {M : Tri.Mesh} {os : List Offer} {r : Index} {b : Box} {vs : Bill}
    (g : Discount) (hr : Ready (plan os)) (cs : List Claim)
    (hc : check M os r b vs cs = true) : Funded M (book g os) r b vs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  intro hb s hs x y z ha
  obtain ⟨hx,hy,hz⟩ := coords hb hs ha hc.1
  rw [← plan_eq]
  exact claim_sound (local_in hb hs) hx hy hz hr hc.2

end LJ.Edge
