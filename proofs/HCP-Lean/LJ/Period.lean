import LJ.PlaneBasis

/-! A primitive positive period normal to the reduced plane. -/
noncomputable section
namespace LJ.Frame
open Finset
variable {C : Cell} (F : Frame C)

def alt : Z3 →+ ℝ where
  toFun w := F.L w 2
  map_zero' := by simp
  map_add' := by intro u v; simp

@[simp] theorem alt_ij (i j : ℤ) : F.alt (F.ij i j) = 0 := F.L_ij_z _ _

theorem alt_int (i : ℤ) (w : Z3) : F.alt (i • w) = i * F.alt w := by
  rw [map_zsmul,zsmul_eq_mul]

theorem above : ∃ w, 0 < F.alt w := by
  by_contra! h
  have hh (w) : F.G (C.B (z w)) 2 = 0 := by
    change F.alt w = 0
    have e := h (-w)
    rw [map_neg] at e
    exact le_antisymm (h w) (neg_nonpos.mp e)
  have zero (x : Coords) : F.G (C.B x) 2 = 0 := by
    have e : x = x 0 • z (1,0,0) + x 1 • z (0,1,0) + x 2 • z (0,0,1) := by
      ext i
      fin_cases i <;> simp [z]
    conv_lhs => rw [e]
    simp only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,hh,smul_zero,add_zero]
  have hh' := zero (C.B.symm (F.G.symm (xyz 0 0 1)))
  simp at hh'

theorem primitive : ∃ w, 0 < F.alt w ∧ ∀ t, 0 < F.alt t → F.alt w ≤ F.alt t := by
  obtain ⟨u,hu⟩ := F.above
  let R := 2 + (F.alt u)^2
  let T := (((C.finite_ball R).toFinset.image Prod.snd).filter (fun v => 0 < F.alt v))
  have aux (v) (hv : 0 < F.alt v) (hle : F.alt v ≤ F.alt u) :
      ∃ w ∈ T, F.alt w = F.alt v := by
    obtain ⟨i,j,he⟩ := F.close (F.L v)
    let w := v - F.ij i j
    have hz : F.alt w = F.alt v := by simp [w]
    rw [← map_sub,norm_L] at he
    change ‖C.lat w‖^2 ≤ 6137/10000+(F.alt v)^2 at he
    have hn : C.radius (false,w) ≤ R := by
      rw [Cell.radius,Cell.pt_false]
      unfold R
      nlinarith [sq_nonneg (‖C.lat w‖-1)]
    refine ⟨w,mem_filter.mpr ⟨mem_image.mpr ⟨(false,w),?_,rfl⟩,hz.symm ▸ hv⟩,hz⟩
    simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hn
  obtain ⟨s,hs,hse⟩ := aux u hu le_rfl
  obtain ⟨w,hw,hmin⟩ := T.exists_min_image F.alt ⟨s,hs⟩
  refine ⟨w,(mem_filter.mp hw).2,?_⟩
  intro t ht
  rcases le_total (F.alt u) (F.alt t) with h|h
  · exact (hmin s hs).trans (hse.trans_le h)
  obtain ⟨d,hd,hd'⟩ := aux t ht h
  exact (hmin d hd).trans_eq hd'

theorem divide (x : ℝ) {H : ℝ} (hH : 0 < H) :
    ∃ k : ℤ, 0 ≤ x - k*H ∧ x - k*H < H := by
  refine ⟨⌊x/H⌋,sub_nonneg.mpr ((le_div_iff₀ hH).mp (Int.floor_le _)),?_⟩
  linarith [(div_lt_iff₀ hH).mp (Int.lt_floor_add_one (x/H))]

structure Primitive (F : Frame C) where
  w : Z3
  pos : 0 < F.alt w
  minimal : ∀ t, 0 < F.alt t → F.alt w ≤ F.alt t

namespace Primitive
variable {F} (p : F.Primitive)

def tri (n : Z3) := F.ij n.1 n.2.1 + n.2.2 • p.w

theorem alt_tri (n : Z3) : F.alt (p.tri n) = n.2.2 * F.alt p.w := by
  rw [tri,map_add,alt_int,alt_ij,zero_add]

theorem surj : Function.Surjective p.tri := by
  intro t
  obtain ⟨k,hk,he⟩ := divide (F.alt t) p.pos
  have hz : F.alt (t - k • p.w) = 0 := by
    rw [map_sub,alt_int]
    rcases hk.eq_or_lt with h|h
    · exact h.symm
    have hw := p.minimal (t - k • p.w) (by rw [map_sub,alt_int];exact h)
    rw [map_sub,alt_int] at hw
    exact (not_le_of_gt he hw).elim
  obtain ⟨i,j,e⟩ := F.base _ hz
  exact ⟨(i,j,k),(sub_eq_iff_eq_add.mp e).symm⟩

theorem inj : Function.Injective p.tri := by
  rintro ⟨i,j,k⟩ ⟨l,m,n⟩ h
  have he := congrArg F.alt h
  rw [alt_tri,alt_tri] at he
  have e : (k:ℝ) = n := mul_right_cancel₀ p.pos.ne' he
  have eq : k = n := by exact_mod_cast e
  subst n
  obtain ⟨rfl,rfl⟩ := F.ij_inj (add_right_cancel h)
  rfl

def index : Equiv.Perm Z3 := Equiv.ofBijective p.tri ⟨p.inj,p.surj⟩

end Primitive
end LJ.Frame
end
