import LJ.HeatProfile

/-! Rational upper evaluations. The exponential is bounded by its tangent followed by 256th powering. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

open Theta

theorem exponential {T h : ℕ} (ht : T ≤ 100) (hh : h ≤ G) :
    (expRaw T h:ℝ)/S ≤ exp (-((T:ℝ)/5*(h/G))) := by
  have b : T*h ≤ 1280*G :=
    Nat.mul_le_mul (ht.trans (by decide)) hh
  have g := gp
  have s := sp
  have hi : (((1280*G-T*h):ℕ):ℝ)/(1280*G) ≤ exp (-((T:ℝ)*h/(1280*G))) := by
    rw [Nat.cast_sub b]
    push_cast
    refine le_trans (le_of_eq ?_) (add_one_le_exp _)
    field_simp
    ring
  have e := pow_le_pow_left₀ (by positivity) hi 256
  rw [div_pow,← exp_nat_mul] at e
  rw [show (↑(256:ℕ):ℝ) * (-((T:ℝ)*h/(1280*G))) = -((T:ℝ)/5*(h/G)) by
    push_cast; ring] at e
  rw [div_le_iff₀ s,mul_comm]
  unfold expRaw
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left e s.le

def warm (y a b : ℝ) :=
  (1021/1000*(82324/1000000) -
    (400*(1+88/5*y)*a + 621*(1+20*y)*b)/16000)/y^2

theorem temp_zero {h : ℝ} (hh : 0 < h) :
    temp 0 h = warm (h/G) (exp (-(88/5*(h/G)))) (exp (-(20*(h/G)))) := by
  have hg := gp
  have sq := sq_sqrt (show 0 ≤ h/G by positivity)
  have e4 : (2*√(h/G))^4 = 16*(h/G)^2 := by
    rw [mul_pow,show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq]
    ring
  have e2 : (2*√(h/G))^2 = 4*(h/G) := by rw [mul_pow,sq]; ring
  simp only [temp,shape,tailC,if_true,rough,cut,cTail,e4,e2,warm]
  rw [show 22/5*(4*(h/G)) = 88/5*(h/G) by ring,
      show 5*(4*(h/G)) = 20*(h/G) by ring]
  ring

theorem heatR_le {h : ℕ} (hl : 0 < h) (hh : h ≤ G) :
    (S:ℝ)*temp 0 h ≤ (heatR h:ℝ) := by
  have hp : 0 < (h:ℝ) := by positivity
  have g := gp
  have s := sp
  have hx := div_pos hp g
  have k := exponential (T:=88) (by decide) hh
  have j := exponential (T:=100) (by decide) hh
  norm_num only [Nat.cast_ofNat,show (100:ℝ)/5=20 by norm_num] at k j
  rw [temp_zero hp]
  refine le_trans (b := (S:ℝ)*warm (h/G) ((expRaw 88 h:ℝ)/S) ((expRaw 100 h:ℝ)/S)) ?_ ?_
  · unfold warm
    gcongr
  · unfold heatR
    dsimp only
    rw [show ∀ n : ℤ, Int.neg n = -n from fun _ => rfl,Int.cast_neg]
    refine le_trans (le_of_eq ?_) (neg_le_neg (div_le _ _ (by push_cast; positivity)))
    unfold warm
    push_cast
    field_simp
    ring

theorem temp_F {m : ℕ} (hm : m ≠ 0) {h : ℝ} (hh : 0 < h) :
    temp m h = (82324/1000000)/(h/G)^2 -
      3*((m:ℝ)/10000)/(128*(h/G)^5) + 315*((m:ℝ)/10000)^2/(16384*(h/G)^8) := by
  have hg := gp
  have sq : (2*√(h/G))^2 = 4*(h/G) := by rw [mul_pow,sq_sqrt (by positivity)]; ring
  have e (n : ℕ) : (2*√(h/G))^(2*n) = (4*(h/G))^n := by rw [pow_mul,sq]
  simp only [temp,shape,tailC,hm,if_false,fine,cTail,show (4:ℕ)=2*2 by decide,
    show (10:ℕ)=2*5 by decide,show (16:ℕ)=2*8 by decide,e]
  ring

theorem heatF_le {h m : ℕ} (hm : m ≠ 0) (hl : 0 < h) :
    (S:ℝ)*temp m h ≤ (heatF m h:ℝ) := by
  have hp : 0 < (h:ℝ) := by positivity
  have g := gp
  have s := sp
  rw [temp_F hm hp]
  unfold heatF
  dsimp only
  rw [show ∀ n : ℤ, Int.neg n = -n from fun _ => rfl,Int.cast_neg]
  refine le_trans (le_of_eq ?_) (neg_le_neg (div_le _ _ (by push_cast; positivity)))
  push_cast
  field_simp
  ring

theorem temperature {h : ℕ} (m : ℕ) (hl : 0 < h) (hh : h ≤ G) :
    (S:ℝ)*temp m h ≤ (capHeat m h:ℝ) := by
  by_cases e : m = 0
  · subst m; exact heatR_le hl hh
  · rw [capHeat,if_neg e]; exact heatF_le e hl

end LJ.Screen
end
