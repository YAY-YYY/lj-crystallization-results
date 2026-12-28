import LJ.Inside

/-! Contraction of a parameter box using the horizontal projection in the closed triangle. -/
noncomputable section
namespace LJ.Screen
open Set Real
set_option maxHeartbeats 1500000

theorem cast_tsub (a b : ℕ) : ((a-b:ℕ):ℝ) = max ((a:ℝ)-b) 0 := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem ceil_half {x : ℝ} {a b : ℕ} (h : 2*x ≤ (a:ℝ)-b) :
    x ≤ (((a-b+1)/2:ℕ):ℝ) := by
  have z : a ≤ b+2*((a-b+1)/2) := by omega
  have zh : (a:ℝ) ≤ (b:ℝ)+2*↑((a-b+1)/2:ℕ) := by exact_mod_cast z
  linarith

variable {B : Box} {v : R6} {h u w : ℝ}

theorem Valid.distances (a : Valid v h u w) :
    v.j-v.x ≤ v.m ∧ v.m ≤ v.j+v.x ∧ v.j-v.y ≤ v.n ∧ v.n ≤ v.j+v.y ∧
    2*v.j ≤ v.m+v.n+v.y+v.d-v.x := by
  have xl := a.xl
  have xy := a.xy
  have sp := a.simplex
  have ex := a.ex
  have ey := a.ey
  have up := a.up
  have wp := a.wp
  have dx := a.dx
  have dl := a.dl
  have x : 0 ≤ v.x := by linarith
  have y : 0 ≤ v.y := by linarith
  have e : v.d ≤ v.y := by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left sp x,mul_le_mul_of_nonneg_right dx wp]
  · nlinarith [mul_nonneg dl wp]
  · nlinarith [mul_le_mul_of_nonneg_left sp y,mul_le_mul_of_nonneg_right e up]
  · nlinarith [mul_nonneg dl up]
  · nlinarith [mul_le_mul_of_nonneg_left sp y,mul_le_mul_of_nonneg_left sp dl,
      mul_le_mul_of_nonneg_right xy up]

theorem Inside.tight (i : Inside B v) (a : Valid v h u w) : Inside (narrow B) v := by
  obtain ⟨⟨xl,xr⟩,⟨yl,yr⟩,⟨jl,jr⟩,⟨ml,mr⟩,⟨nl,nr⟩,⟨dl,dr⟩⟩ := i
  obtain ⟨a1,a2,a3,a4,a5⟩ := a.distances
  have xx := a.xy
  have dx := a.dx
  have az := a.wl
  unfold W at az
  let X := min B.r.x B.r.y
  let D := min B.r.d X
  let x := max B.l.x B.l.d
  let M := min B.r.m (B.r.j+X)
  let N := min B.r.n (B.r.j+B.r.y)
  have hx : (x:ℝ) ≤ v.x := by unfold x; rw [Nat.cast_max]; exact max_le xl (dl.trans dx)
  have hX : v.x ≤ (X:ℝ) := by unfold X; rw [Nat.cast_min]; exact le_min xr (xx.trans yr)
  have hD : v.d ≤ (D:ℝ) := by unfold D; rw [Nat.cast_min]; exact le_min dr (dx.trans hX)
  have hM : v.m ≤ (M:ℝ) := by
    unfold M; rw [Nat.cast_min,Nat.cast_add]; exact le_min mr (a2.trans (add_le_add jr hX))
  have hN : v.n ≤ (N:ℝ) := by
    unfold N; rw [Nat.cast_min,Nat.cast_add]; exact le_min nr (a4.trans (add_le_add jr yr))
  refine ⟨⟨hx,hX⟩,⟨?_,yr⟩,⟨jl,?_⟩,⟨?_,hM⟩,⟨?_,hN⟩,⟨dl,hD⟩⟩
  · change ((max B.l.y B.l.x:ℕ):ℝ) ≤ v.y
    rw [Nat.cast_max]; exact max_le yl (xl.trans xx)
  · change v.j ≤ ↑(min (min (min B.r.j (M+X)) (N+B.r.y))
      (min (M+N+D-760384) ((M+N+B.r.y+D-x+1)/2)))
    simp only [Nat.cast_min,le_min_iff]
    refine ⟨⟨⟨jr,?_⟩,?_⟩,?_,?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · rw [cast_tsub]; apply le_max_of_le_left; push_cast; linarith
    · apply ceil_half; push_cast; linarith
  · change ↑(max B.l.m (B.l.j-X)) ≤ v.m
    rw [Nat.cast_max,cast_tsub]
    exact max_le ml (max_le (by linarith) (by linarith [a.low,a.hm]))
  · change ↑(max B.l.n (B.l.j-B.r.y)) ≤ v.n
    rw [Nat.cast_max,cast_tsub]
    exact max_le nl (max_le (by linarith) (by linarith [a.low,a.hn]))

theorem Inside.diag (i : Inside B v) (a : Valid v h u w) :
    Within B.zl B.zr (Z v) ∧ Within B.wl B.wr (W v) := by
  obtain ⟨⟨xl,xr⟩,⟨yl,yr⟩,⟨jl,jr⟩,⟨ml,mr⟩,⟨nl,nr⟩,⟨dl,dr⟩⟩ := i
  have t := a.wl
  have xx := a.xy
  have dx := a.dx
  unfold W at t
  simp only [Within,Box.zl,Box.zr,Box.wl,Box.wr,Nat.cast_max,cast_tsub,Nat.cast_add,Nat.cast_ofNat,Z,W]
  refine ⟨⟨max_le ?_ (max_le ?_ ?_),le_max_of_le_left ?_⟩,
    ⟨max_le t (max_le ?_ ?_),le_max_of_le_left ?_⟩⟩ <;> linarith [a.xl]

end LJ.Screen
end
