import LJ.BallBound

/-! Parity constraints for short vectors and short translated points. -/
noncomputable section
namespace LJ.Cell
open Finset

structure Packing (C : Cell) : Prop where
  sep : ∀ {s : Site}, s ≠ origin → 872/1000 < C.radius s
  close : (C.near (891/1000)).card < 2
  ten : 9 < (C.near (1100/1000)).card
  eleven : 10 < (C.near (1150/1000)).card
  twelve : 11 < (C.near (1230/1000)).card

variable {C : Cell}

@[simp] theorem lat_neg (C : Cell) (u : Z3) : C.lat (-u) = -C.lat u := by
  simpa using C.lat_sub 0 u

@[simp] theorem false_ne {u : Z3} : (false,u) ≠ origin ↔ u ≠ 0 := by simp [origin]
@[simp] theorem true_ne (u : Z3) : (true,u) ≠ origin := by simp [origin]

theorem z3_opp {u : Z3} (hu : u ≠ 0) : u ≠ -u := by
  rintro h
  apply hu
  have a := congrArg Prod.fst h
  have b := congrArg (fun z : Z3 => z.2.1) h
  have c := congrArg (fun z : Z3 => z.2.2) h
  simp at a b c
  exact Prod.ext (by change u.1 = 0; omega)
    (Prod.ext (by change u.2.1 = 0; omega) (by change u.2.2 = 0; omega))

theorem Packing.same_sep (h : C.Packing) {u : Z3} (hu : u ≠ 0) : 891/1000 < ‖C.lat u‖ := by
  by_contra! he
  apply not_le_of_gt h.close
  apply one_lt_card.mpr
  refine ⟨(false,u),mem_near.mpr ⟨false_ne.mpr hu,by simpa [radius] using he⟩,
    (false,-u),mem_near.mpr ⟨false_ne.mpr (neg_ne_zero.mpr hu),by simpa [radius] using he⟩,?_⟩
  exact fun e => z3_opp hu (congrArg Prod.snd e)

def parity (s : Site) : Fin 2 × Fin 2 × Fin 2 :=
  (⟨(s.2.1%2).toNat,by omega⟩,⟨(s.2.2.1%2).toNat,by omega⟩,⟨(s.2.2.2%2).toNat,by omega⟩)

theorem parity_decomp {u v : Z3} (h : parity (true,u) = parity (true,v)) :
    ∃ a b : Z3, u = a+b ∧ v = a-b := by
  simp only [parity,Prod.mk.injEq, Fin.mk.injEq] at h
  refine ⟨((u.1+v.1)/2,(u.2.1+v.2.1)/2,(u.2.2+v.2.2)/2),
    ((u.1-v.1)/2,(u.2.1-v.2.1)/2,(u.2.2-v.2.2)/2),?_⟩
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  omega

theorem Packing.cross_inj (h : C.Packing) {u v : Z3}
    (hu : ‖C.lat u+C.d‖ ≤ 1230/1000) (hv : ‖C.lat v+C.d‖ ≤ 1230/1000)
    (hp : parity (true,u) = parity (true,v)) : u = v := by
  obtain ⟨a,b,rfl,rfl⟩ := parity_decomp hp
  by_cases hb : b = 0
  · simp [hb]
  have ha : 872/1000 < ‖C.lat a + C.d‖ := by simpa [radius] using h.sep (true_ne a)
  rw [lat_add, add_right_comm] at hu
  rw [lat_sub, sub_add_eq_add_sub] at hv
  have he := parallelogram_law_with_norm ℝ (C.lat a+C.d) (C.lat b)
  nlinarith only [he, sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1230/1000) |>.mpr hu,
    sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1230/1000) |>.mpr hv,
    sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 872/1000) (norm_nonneg _) |>.mpr ha,
    sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 891/1000) (norm_nonneg _) |>.mpr (h.same_sep hb)]

def cross (C : Cell) := (C.near (1230/1000)).filter (fun i => i.1 = true)

theorem Packing.cross_card (h : C.Packing) : C.cross.card ≤ 8 := by
  have aux : Set.InjOn parity C.cross := by
    rintro ⟨i,u⟩ hu ⟨j,v⟩ hv hp
    obtain ⟨hu, rfl⟩ := mem_filter.mp hu
    obtain ⟨hv, rfl⟩ := mem_filter.mp hv
    congr 1
    exact h.cross_inj (by simpa [radius] using (mem_near.mp hu).2)
      (by simpa [radius] using (mem_near.mp hv).2) hp
  exact (card_le_card_of_injOn parity (t := univ) (by intros; simp) aux).trans (by simp)

end LJ.Cell
end
