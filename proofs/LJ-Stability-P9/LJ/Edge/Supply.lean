import LJ.Edge.Charges

noncomputable section
namespace LJ.Edge.Tensor
open Real

variable {o : Offer} {D : ℕ} {h : Hint} {t : Triple} {p r w : ℤ}

theorem rate_le (hd : 0 < D) (hn : 0 < h.n) (ht : testRate D h t p = true) :
    0 < t.x ∧ (h.lo:ℝ)/D ≤ (t.x:ℝ)/D ∧ (t.x:ℝ)/D ≤ (h.hi:ℝ)/D ∧
    0 ≤ rate p ∧ rate p ≤ ((h.c:ℝ) + h.m * ((t.x:ℝ)/D)) / h.n := by
  simp only [testRate,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨hx,hl⟩,hu⟩,hp⟩,hs⟩
  have hh : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have hh' : (0:ℝ) < h.n := Nat.cast_pos.mpr hn
  refine ⟨hx,div_le_div_of_nonneg_right (by exact_mod_cast hl) hh.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hu) hh.le,?_,?_⟩
  · unfold rate; positivity
  · have hf := (Int.cast_le (R:=ℝ)).mpr hs
    unfold unit at hf
    push_cast at hf
    unfold rate
    field_simp
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hf]

theorem sq_rad (hd : 0 < D) (hx : 0 < t.x)
    (hc : 4*t.x*D*r^2 ≤ delta t*unit^2) :
    rate r ^ 2 ≤ alt (t.x/D) (t.y/D) (t.z/D) := by
  have hh : (0:ℝ) < t.x := Int.cast_pos.mpr hx
  have hn : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have hf := (Int.cast_le (R:=ℝ)).mpr hc
  rw [Int.cast_mul (delta t), delta_eq hd t hx] at hf
  unfold unit at hf
  push_cast at hf
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ) < 4*(t.x:ℝ)*D by positivity)).mp
  unfold rate
  linarith only [hf]

theorem lin_rad (hd : 0 < D) (hx : 0 < t.x)
    (hc : 4*t.x*D*r*h.cap ≤ delta t*unit^2) (hu : t.y*unit^2 ≤ (h.cap:ℤ)^2*D) :
    (t.y:ℝ)/D ≤ rate h.cap ^ 2 ∧ rate r * rate h.cap ≤ alt (t.x/D) (t.y/D) (t.z/D) := by
  have hh : (0:ℝ) < t.x := Int.cast_pos.mpr hx
  have hn : (0:ℝ) < D := Nat.cast_pos.mpr hd
  constructor
  · have hf := (Int.cast_le (R:=ℝ)).mpr hu
    unfold unit at hf
    push_cast at hf
    unfold rate
    push_cast
    rw [div_le_iff₀ hn]
    linarith only [hf]
  · have hf := (Int.cast_le (R:=ℝ)).mpr hc
    rw [Int.cast_mul (delta t),delta_eq hd t hx] at hf
    unfold unit at hf
    push_cast at hf
    apply (mul_le_mul_iff_of_pos_left (show (0:ℝ) < 4*(t.x:ℝ)*D by positivity)).mp
    unfold rate
    push_cast
    linarith only [hf]

variable {F : Frame} {v : Deal} {A : Average} {x y z : ℝ}

def V8.rates (v : V8) (i : Key) := rate (v.get i)

theorem val_rates (v : V8) : A.val v.rates = A.val (fun i => (v.get i:ℝ)) / 100000000000000 :=
  A.div _ _

theorem rad_ok (hd : 0 < F.den) (hp : ∀ i, 0 < (F.atKey i).x)
    (ht : ∀ i, testRad o F.den h (F.atKey i) (h.rad.get i) = true)
    (hx : A.val F.X = x^2) (hy : A.val F.Y = y^2) (hz : A.val F.Z = z^2) :
    0 < x^2 ∧ ((o.β=0 ∨ (h.v=0 ∧ h.w=0)) ∨ A.val h.rad.rates ≤ rho x y z) := by
  have hn : (0:ℝ) < F.den := Nat.cast_pos.mpr hd
  have hh (i : Key) : (1:ℝ)/F.den ≤ F.X i := by
    have hj : (1:ℤ) ≤ (F.atKey i).x := hp i
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) hn.le
  have ha : 0 < A.val F.X := lt_of_lt_of_le (by positivity) (A.ge hh)
  refine ⟨ha.trans_eq hx,?_⟩
  by_cases skip : o.b=0 ∨ (h.v=0 ∧ h.w=0)
  · left
    exact skip.imp_left (fun h => by simp [Offer.β,h])
  right
  have hpos (i : Key) : 0 < F.X i := lt_of_lt_of_le (by positivity) (hh i)
  suffices A.val h.rad.rates ≤ sqrt (alt (A.val F.X) (A.val F.Y) (A.val F.Z)) by
    rw [hx,hy,hz] at this
    exact this
  simp only [testRad,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,if_neg skip] at ht
  by_cases hc : h.cap=0
  · apply A.root_val ha hpos
    intro i
    exact sq_rad hd (hp i) (by simpa [hc] using ht i)
  · have hh' (i : Key) := lin_rad (h:=h) (r:=h.rad.get i) hd (hp i)
      (by have hi := ht i; simp [hc] at hi; exact hi.1)
      (by have hi := ht i; simp [hc] at hi; exact hi.2)
    have ht' : 0 < rate h.cap := by
      have hc' := Nat.pos_of_ne_zero hc
      unfold rate
      positivity
    exact A.signed_val ha hpos ht' (fun i => (hh' i).1) (fun i => (hh' i).2)

theorem deal_sound (hr : o.ramp.ready = true) (hc : testDeal o F h v = true)
    (hx : A.val F.X = x^2) (hy : A.val F.Y = y^2) (hz : A.val F.Z = z^2) :
    A.val v.weight.rates * A.val v.arc.rates ≤ o.payment x y z := by
  simp only [testDeal,headOK,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hL,hj⟩,hl⟩,hc⟩ := hc
  have ht (i : Key) := all8_spec hc i
  simp only [testKey,Bool.and_eq_true] at ht
  obtain ⟨hd,hn,hw⟩ := Ramp.line_sound hr hL
  have hv (i : Key) := rate_le hd hn (ht i).1.1
  have wp : 0 ≤ A.val v.weight.rates := A.ge fun i => (hv i).2.2.2.1
  have wh : A.val v.weight.rates ≤ o.ramp.val (x^2) := by
    have h1 : A.val v.weight.rates ≤ A.val (fun i => ((h.c:ℝ)+h.m*F.X i)/h.n) :=
      A.mono fun i => (hv i).2.2.2.2
    rw [A.div,A.add,A.const,A.scale,hx] at h1
    apply h1.trans
    apply hw
    rw [← hx]
    exact ⟨A.ge (fun i => (hv i).2.1),A.le (fun i => (hv i).2.2.1)⟩
  have ha : A.val v.arc.rates ≤ price o.α o.β x y z := by
    obtain ⟨hx',hR⟩ := rad_ok hd (fun i => (hv i).1) (fun i => (ht i).1.2) hx hy hz
    have h1 : A.val v.arc.rates ≤ A.val (fun i =>
        twoArcs o.α o.β h.j h.v h.l h.w (F.X i) (F.Y i) (F.Z i) (h.rad.rates i)) :=
      A.mono fun i => testArc_le hd (ht i).2
    rw [A.arcs,hx,hy,hz] at h1
    exact h1.trans (two_le hj hl (by unfold Offer.β;positivity) _ _ _ _ hx' hR)
  exact (mul_le_mul_of_nonneg_left ha wp).trans
    (mul_le_mul_of_nonneg_right wh (price_pos _ _ _ _ _))

theorem deal_paid {p : Pack.Point} (hp : InUnit p) (hr : o.ramp.ready = true)
    (hc : testDeal o F h v = true)
    (hx : (average hp).val F.X = x^2) (hy : (average hp).val F.Y = y^2)
    (hz : (average hp).val F.Z = z^2) :
    100 * (v.weight.ev p * v.arc.ev p) ≤ 10^30 * o.payment x y z := by
  have hh := deal_sound hr hc hx hy hz
  rw [val_rates,val_rates] at hh
  change (v.weight.ev p/100000000000000) * (v.arc.ev p/100000000000000) ≤ o.payment x y z at hh
  linarith only [hh]

end LJ.Edge.Tensor
end
