import LJ.Scale

/-! HCP with a free positive layer spacing h and unit in-plane edge. -/
noncomputable section
namespace LJ

def hexMap (h : Pos) : Coords ≃ₗ[ℝ] Coords where
  toFun x := ![x 0 + x 1 / 2, Real.sqrt 3 * x 1 / 2, 2 * h.val * x 2]
  invFun y := ![y 0 - y 1 / Real.sqrt 3, 2*y 1 / Real.sqrt 3, y 2 / (2*h.val)]
  left_inv x := by
    have hs := Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 3)
    have hh := h.property
    ext i
    fin_cases i <;> simp <;> field_simp
    ring
  right_inv y := by
    have hs := Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 3)
    have hh := h.property
    ext i
    fin_cases i <;> simp <;> field_simp
    ring
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

def hexBasis (h : Pos) : Coords ≃L[ℝ] E :=
  (hexMap h).toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm

def hole : Coords := ![1/3, 1/3, 1/2]

def hcp (h : Pos) : Cell where
  B := hexBasis h
  d := hexBasis h hole
  disjoint n e := by
    have hh : (n.2.2 : ℝ) = 1 / 2 := congrFun ((hexBasis h).injective e) 2
    have hf : 2 * n.2.2 = 1 := by
      exact_mod_cast (show (2:ℝ)*n.2.2 = 1 by linarith)
    omega

def H (a h : Pos) := (hcp h).scale a
def flag (s : Site) : ℝ := if s.1 then 1 else 0
def rowX (s : Site) := (s.2.1 : ℝ) + flag s / 3
def rowY (s : Site) := (s.2.2.1 : ℝ) + flag s / 3
def layer (s : Site) := 2 * (s.2.2.2 : ℝ) + flag s
def horiz (s : Site) := rowX s ^ 2 + rowX s * rowY s + rowY s ^ 2
def vert (s : Site) := layer s ^ 2
def q (b : ℝ) (s : Site) := horiz s + b * vert s

theorem hexBasis_apply (h : Pos) (x : Coords) :
    hexBasis h x = !₂[x 0 + x 1 / 2, Real.sqrt 3 * x 1 / 2, 2 * h.val * x 2] := rfl

theorem hcp_pt (h : Pos) (s : Site) : (hcp h).pt s =
    !₂[rowX s + rowY s/2, Real.sqrt 3 * rowY s/2, h.val * layer s] := by
  rcases s with ⟨_|_, n⟩ <;> ext i <;> fin_cases i <;>
    simp [Cell.pt, Cell.lat, hcp, hexBasis_apply, hole, z, rowX, rowY, layer, flag] <;> ring

theorem horiz_nn (s : Site) : 0 ≤ horiz s := by
  unfold horiz
  nlinarith [sq_nonneg (rowX s + rowY s), sq_nonneg (rowX s), sq_nonneg (rowY s)]

theorem vert_nn (s : Site) : 0 ≤ vert s := sq_nonneg _

@[simp] theorem q_origin (b : ℝ) : q b origin = 0 := by
  simp [q,horiz,rowX,rowY,vert,layer,flag,origin]

theorem hcp_sq (h : Pos) (s : Site) : (hcp h).radius s ^ 2 = q (h.val^2) s := by
  rw [Cell.radius, hcp_pt, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [q, horiz, vert]
  linear_combination (rowY s ^ 2 / 4) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

def height (b : Pos) : Pos := ⟨Real.sqrt b.val, Real.sqrt_pos_of_pos b.property⟩
@[simp] theorem height_sq (b : Pos) : (height b).val ^ 2 = b.val :=
  Real.sq_sqrt b.property.le

theorem q_pos {b : ℝ} (hb : 0 < b) {s : Site} (hs : s ≠ origin) : 0 < q b s := by
  simpa only [hcp_sq, height_sq] using
    pow_pos ((hcp (height ⟨b,hb⟩)).radius_pos hs) 2

theorem hcp_term (h : Pos) (j : ℕ) (s : Site) :
    (hcp h).term (2*j) s = 1 / q (h.val^2) s ^ j := by
  rw [Cell.term, pow_mul, hcp_sq]

/-- The global statement for one fixed positive parameter pair. -/
def Wins (a h : Pos) : Prop :=
  ∀ C : Cell, (H a h).energy ≤ C.energy ∧
    (C.energy = (H a h).energy ↔ C.Congruent (H a h))

/-- Theorem 1, without the ancillary decimal enclosures. -/
def TwoSiteHCP : Prop := ∃! p : Pos × Pos, Wins p.1 p.2

end LJ
end
