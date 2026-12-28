import LJ.Edge.Arc
import LJ.Edge.Frame
import LJ.Edge.Ramp

/-! Integer inequalities for Bernstein coefficients of the two factors. -/
namespace LJ.Edge
open Tensor
open Stability.Bond (d)

structure Offer where
  a : ℕ
  b : ℕ
  ramp : Ramp

noncomputable def Offer.α (o : Offer) := (o.a:ℝ)/100
noncomputable def Offer.β (o : Offer) := (o.b:ℝ)/100
noncomputable def Offer.payment (o : Offer) (x y z : ℝ) :=
  o.ramp.val (x^2) * price o.α o.β x y z

theorem Offer.payment_pos (o : Offer) (x y z : ℝ) : 0 ≤ o.payment x y z :=
  mul_nonneg (o.ramp.val_nonneg _) (price_pos _ _ _ _ _)

namespace Tensor

structure Hint where
  lo : ℕ
  hi : ℕ
  c : ℤ
  m : ℤ
  n : ℕ
  j : ℕ
  v : ℕ
  l : ℕ
  w : ℕ
  cap : ℕ
  rad : V8

def unit : ℤ := 100000000000000
def width : ℤ := 1048576
def rawBase (a b D : ℤ) (t : Triple) :=
  580644*D - 200*((100-a)*100*t.y + 100*a*t.z - a*(100-a)*t.x + b^2*D)
def delta (t : Triple) : ℤ := 4*t.x*t.y - (t.x+t.y-t.z)^2

def headOK (o : Offer) (D : ℕ) (h : Hint) :=
  o.ramp.line h.lo h.hi D h.c h.m h.n && Slope.check h.j h.v && Slope.check h.l h.w

def testRate (D : ℕ) (h : Hint) (t : Triple) (p : ℤ) :=
  decide (0 < t.x) && decide ((h.lo:ℤ) ≤ t.x) && decide (t.x ≤ (h.hi:ℤ)) &&
  decide (0 ≤ p) && decide (p*h.n*D ≤ unit*(h.c*D+h.m*t.x))

def testRad (o : Offer) (D : ℕ) (h : Hint) (t : Triple) (r : ℤ) :=
  if o.b == 0 || (h.v == 0 && h.w == 0) then true
  else if h.cap == 0 then decide (4*t.x*D*r^2 ≤ delta t*unit^2)
  else decide (4*t.x*D*r*h.cap ≤ delta t*unit^2) &&
       decide (t.y*unit^2 ≤ (h.cap:ℤ)^2*D)

def testArc (o : Offer) (D : ℕ) (h : Hint) (t : Triple) (r w : ℤ) :=
  decide (2*w*width*580644*D*unit ≤
      unit^2 * (h.j*rawBase o.a o.b D t + h.l*rawBase (100-(o.a:ℤ)) o.b D t) +
      40000*o.b*r*((h.v:ℤ)+h.w)*width*D)

def testKey (o : Offer) (F : Frame) (h : Hint) (v : Deal) (k : Key) :=
  let t := F.atKey k
  let r := h.rad.get k
  testRate F.den h t (v.weight.get k) && testRad o F.den h t r &&
    testArc o F.den h t r (v.arc.get k)

def all8 (p : Key → Bool) :=
  p (false,false,false) && p (false,false,true) && p (false,true,false) && p (false,true,true) &&
  p (true,false,false) && p (true,false,true) && p (true,true,false) && p (true,true,true)

theorem all8_spec {p : Key → Bool} (hp : all8 p = true) (k : Key) : p k = true := by
  simp only [all8,Bool.and_eq_true] at hp
  obtain ⟨a,b,c⟩ := k
  cases a <;> cases b <;> cases c <;> tauto

def testDeal (o : Offer) (F : Frame) (h : Hint) (v : Deal) :=
  headOK o F.den h && all8 (testKey o F h v)

noncomputable def rate (w : ℤ) := (w:ℝ) / 100000000000000

theorem rawBase_eq (a b : ℤ) {D : ℕ} (hd : 0 < D) (t : Triple) :
    (rawBase a b D t:ℝ) = 580644 * (D:ℝ) *
      base (a/100) (b/100) (t.x/D) (t.y/D) (t.z/D) := by
  have hn : (0:ℝ) < D := Nat.cast_pos.mpr hd
  unfold rawBase base d
  push_cast
  field_simp
  ring

theorem delta_eq {D : ℕ} (hd : 0 < D) (t : Triple) (hx : 0 < t.x) :
    (delta t:ℝ) = 4 * (t.x:ℝ) * D * alt (t.x/D) (t.y/D) (t.z/D) := by
  have hn : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have hp : (0:ℝ) < t.x := Int.cast_pos.mpr hx
  unfold delta alt
  push_cast
  field_simp
  ring

variable {o : Offer} {D : ℕ} {h : Hint} {t : Triple} {p r w : ℤ}

theorem testArc_le (hd : 0 < D) (hc : testArc o D h t r w = true) :
    rate w ≤ twoArcs o.α o.β h.j h.v h.l h.w (t.x/D) (t.y/D) (t.z/D) (rate r) := by
  have hn : (0:ℝ) < D := Nat.cast_pos.mpr hd
  simp only [testArc,decide_eq_true_eq] at hc
  have hh := (Int.cast_le (R:=ℝ)).mpr hc
  simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,rawBase_eq _ _ hd] at hh
  unfold width unit at hh
  push_cast at hh
  unfold rate twoArcs lineArc Offer.α Offer.β Slope.frac Slope.rate Slope.unit Slope.width d
  rw [show 1 - (o.a:ℝ)/100 = (100-o.a:ℝ)/100 by ring]
  apply (mul_le_mul_iff_of_pos_left hn).mp
  norm_num
  linarith only [hh]

end Tensor
end LJ.Edge
