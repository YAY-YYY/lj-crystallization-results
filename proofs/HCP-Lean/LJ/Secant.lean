import LJ.Chord
import LJ.CoverBox

/-! Downward rounding of both endpoints and of the nonnegative chord slope. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

theorem phi_le {q : ℕ} (hq : 0 < q) :
    (phi q:ℝ) ≤ (S:ℝ)*(under (q/G)+3) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  by_cases h : q ≤ 1209999
  · have he : (q:ℝ)/G ≤ cutQ := by
      have ht : (q:ℝ) ≤ 1209999 := by exact_mod_cast h
      norm_num [G,cutQ]
      linarith
    rw [phi,(Nat.ble_eq.mpr h)]
    change ((70138295760+123000*q:ℕ):ℝ) ≤ _
    rw [under,if_pos he]
    norm_num [G,S,constant,V,cutQ]
    linarith
  have he : cutQ ≤ (q:ℝ)/G := by
    have hu : (1210000:ℝ) ≤ q := by exact_mod_cast (show 1210000 ≤ q by omega)
    norm_num [G,cutQ]
    linarith
  have hu : under ((q:ℝ)/G) = V (q/G) := by
    unfold under
    split
    next h' => rw [le_antisymm h' he,constant]; ring
    · rfl
  have hf : Nat.ble q 1209999 = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h)
  rw [hu,phi,hf]
  change (((S*(3*(q^3*q^3)+G^6-2*G^3*q^3)/(q^3*q^3)):ℕ):ℝ) ≤ _
  have k : 2*G^3*q^3 ≤ 3*(q^3*q^3)+G^6 := by
    nlinarith [sq_nonneg ((G:ℤ)^3-(q:ℤ)^3)]
  have a := Nat.div_mul_le_self (S*(3*(q^3*q^3)+G^6-2*G^3*q^3)) (q^3*q^3)
  apply (mul_le_mul_iff_of_pos_right (show 0 < ((q^3*q^3:ℕ):ℝ) by positivity)).mp
  have aa := (Nat.cast_le (α := ℝ)).mpr a
  rw [Nat.cast_mul] at aa
  refine aa.trans (le_of_eq ?_)
  rw [Nat.cast_mul,Nat.cast_sub k]
  norm_num [V,G,S]
  field_simp
  ring

def rate (l r : ℕ) := (phi r-phi l)*G/(r-l)

theorem rate_le {l r : ℕ} (lr : l ≤ r) :
    (G:ℝ)*↑(min (phi l) (phi r)) + (rate l r:ℝ)*((r:ℝ)-l) ≤ (G:ℝ)*phi r := by
  have a := Nat.div_mul_le_self ((phi r-phi l)*G) (r-l)
  have b : G*min (phi l) (phi r)+rate l r*(r-l) ≤ G*phi r := by
    calc
      _ ≤ G*min (phi l) (phi r)+(phi r-phi l)*G := Nat.add_le_add_left a _
      _ = _ := by rw [mul_comm (phi r-phi l),← mul_add]; congr 1; omega
  have z := (Nat.cast_le (α := ℝ)).mpr b
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub lr] using z

def floorLine (l r : ℕ) (x : ℝ) :=
  (G:ℝ)*↑(min (phi l) (phi r)) + (rate l r:ℝ)*(x-l)

private theorem scale_iff (l r : ℕ) (x y : ℝ) :
    floorLine l r x ≤ (S:ℝ)*G*(y+3) ↔
    (floorLine l r 0 / ((S:ℝ)*G)-3) + ((rate l r:ℝ)/S)*(x/G) ≤ y := by
  have hg := gp
  have hs := sp
  rw [show floorLine l r 0 / ((S:ℝ)*G)-3 + ((rate l r:ℝ)/S)*(x/G) =
      floorLine l r x / ((S:ℝ)*G)-3 by unfold floorLine; field_simp; ring]
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  rw [mul_comm ((S:ℝ)*G)]

theorem floorLine_le {l r : ℕ} {x : ℝ} (hl : 0 < l) (i : Within l r x) :
    floorLine l r x ≤ (S:ℝ)*G*(V (x/G)+3) := by
  have hr := hl.trans_le i.le
  have e (q : ℕ) (h : 0 < q) : (G:ℝ)*phi q ≤ (S:ℝ)*G*(under (q/G)+3) := by
    rw [mul_comm (S:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (phi_le h) gp.le
  rw [scale_iff]
  refine under_line (div_pos (by positivity) gp) (div_le_div_of_nonneg_right i.1 gp.le)
    (div_le_div_of_nonneg_right i.2 gp.le) ?_ ?_
  · rw [← scale_iff]
    unfold floorLine
    rw [sub_self,mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) gp.le).trans (e l hl)
  · rw [← scale_iff]
    exact (rate_le i.le).trans (e r hr)

end LJ.Screen
end
