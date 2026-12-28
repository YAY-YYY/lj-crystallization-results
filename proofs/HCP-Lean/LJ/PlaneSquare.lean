import LJ.Table

/-! On the central plane exactly one of each opposite pair contributes. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 160000

open Finset

def node (P : Plane) (A : Cap) (g : ℝ) (r : Row) :=
  V (q0 P r.1 r.2)/2 + V (q1 P A g r.1 r.2)

def picked (P : Plane) (r : Row) := if pick r then V (q0 P r.1 r.2) else 0

theorem square_neg {r : Row} {n : ℕ} (h : r ∈ square n) : -r ∈ square n := by
  simp only [square,mem_product,side,Finset.mem_Icc,Prod.fst_neg,Prod.snd_neg] at h ⊢
  omega

theorem reflect (f : Row → ℝ) (n : ℕ) :
    ∑ r ∈ square n, f (-r) = ∑ r ∈ square n, f r :=
  sum_nbij' (fun r => -r) (fun r => -r) (fun _ h => square_neg h) (fun _ h => square_neg h)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)

theorem q0_neg (P : Plane) (r : Row) : q0 P (-r).1 (-r).2 = q0 P r.1 r.2 := by
  simp [q0,Plane.loc]
  ring

theorem picked_pair (P : Plane) (r : Row) :
    picked P r + picked P (-r) = V (q0 P r.1 r.2) := by
  unfold picked
  rw [q0_neg]
  rcases r with ⟨i,j⟩
  by_cases h : i = 0 ∧ j = 0
  · simp [h.1,h.2,pick,V,q0,Plane.loc]
  simp only [pick,Prod.fst_neg,Prod.snd_neg,decide_eq_true_eq]
  split <;> split <;> first | omega | ring

variable (P : Plane) (A : Cap) (g : ℝ)

theorem pick_sum (n : ℕ) : (∑ r ∈ square n, picked P r) =
    ∑ r ∈ square n, V (q0 P r.1 r.2)/2 := by
  have e := sum_congr (s₁:=square n) rfl (fun r _ => picked_pair P r)
  rw [sum_add_distrib,reflect] at e
  rw [← sum_div]
  linarith

private theorem flat (l : List Row) :
    ((l.flatMap atIJ).map (fun e => V (actual P A g e))).sum =
      (l.map (fun r => picked P r + V (q1 P A g r.1 r.2))).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    congr 1
    by_cases h : pick r = true <;> simp [atIJ,picked,h,actual]

theorem square_sum : (∑ r ∈ square 6, node P A g r) =
    seven (params P A g) + sumV rows (params P A g) := by
  rw [← table_sum,stencil,flat,← List.sum_toFinset _ sites13_nodup,sites13_eq]
  simp only [node,sum_add_distrib,pick_sum]

theorem V_incr {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) : V x ≤ V y := by
  have xx : 0 < x := by linarith
  have yy : 0 < y := by linarith
  have e (z : ℝ) : V z = (1-1/z^3)^2-1 := by unfold V; ring
  rw [e,e]
  have k := one_le_pow₀ hx (n:=3)
  have b := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < x^3)
    (pow_le_pow_left₀ xx.le h 3)
  exact sub_le_sub (pow_le_pow_left₀
    (sub_nonneg.mpr (div_le_self zero_le_one k)) (sub_le_sub le_rfl b) 2) le_rfl

theorem node_clip (r : Row) : node P A (clip A) r ≤ node P A A.g r := by
  unfold node
  apply add_le_add le_rfl
  rcases le_total A.g 1 with h|h
  · rw [clip,min_eq_left h]
  rw [clip,min_eq_right h]
  unfold q1
  apply V_incr
  · linarith [P.loc_nonneg (-A.X P) (-A.Y P) r.1 r.2]
  · exact add_le_add le_rfl (pow_le_pow_left₀ zero_le_one h _)

theorem node_sum (f : P.Fits A) :
    Summable (node P A A.g) ∧ (∑' r, node P A A.g r) = P.center + P.near A := by
  let e := Equiv.prodComm ℤ ℤ
  let b := P.item 0 0 0
  let d := P.item (-A.X P) (-A.Y P) A.g
  have h : node P A A.g = fun r => b (e r)/2 + d (e r) := by
    ext r
    simp [node,b,d,e,Plane.item,q0,q1]
  have hb : Summable (fun r => b (e r)) := f.1.comp_injective e.injective
  have hd : Summable (fun r => d (e r)) := f.2.comp_injective e.injective
  rw [h]
  refine ⟨(hb.div_const 2).add hd,?_⟩
  rw [(hb.div_const 2).tsum_add hd,tsum_div_const,e.tsum_eq b,e.tsum_eq d]
  rfl

end LJ.Screen
end
