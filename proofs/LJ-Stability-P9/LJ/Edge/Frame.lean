import LJ.Edge.Ledger
import LJ.Edge.Average

/-! Eight exact vertices in physical squared-distance units. -/
namespace LJ.Edge.Tensor
open LJ.Pack LJ.Tri

structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ

structure Frame where
  den : ℕ
  atKey : Key → Triple

def numerator (i : Band) (w : Cell) (k : Bool) : ℤ :=
  (i.a:ℤ)^2 * (w.n - (top w k:ℤ)) + (i.b:ℤ)^2 * top w k

def frame (M : Mesh) (r : Index) (b : Box) : Frame :=
  let i := M.band r.1
  let j := M.band r.2.1
  let outer := r.2.2 == M.size
  let D := if outer then product i j else 1
  let H := M.node M.size
  let a := b.1.n
  let c := b.2.1.n
  let d := b.2.2.n
  ⟨1000000*size b*D,fun k =>
    let x := numerator i b.1 k.1
    let y := numerator j b.2.1 k.2.1
    ⟨x*c*d*D,y*a*d*D,
      if outer then (H:ℤ)^2*a*c*d*D + top b.2.2 k.2.2 *
        (((i.sum:ℤ)+j.sum)*(j.sum*x*c+i.sum*y*a)-(D:ℤ)*H^2*a*c)
      else numerator (M.band r.2.2) b.2.2 k.2.2*a*c⟩⟩

noncomputable def Frame.X (F : Frame) (k : Key) := ((F.atKey k).x:ℝ)/F.den
noncomputable def Frame.Y (F : Frame) (k : Key) := ((F.atKey k).y:ℝ)/F.den
noncomputable def Frame.Z (F : Frame) (k : Key) := ((F.atKey k).z:ℝ)/F.den

noncomputable def cornerPt (b : Box) (k : Key) : Point :=
  (coord b.1 k.1,coord b.2.1 k.2.1,coord b.2.2 k.2.2)

theorem num_eq (i : Band) (w : Cell) (hw : w.lt) (k : Bool) :
    (numerator i w k:ℝ) = i.sq (coord w k) * w.n := by
  have hh := hw.pos
  unfold numerator Band.sq coord
  push_cast
  field_simp

variable {M : Mesh} {r : Index} {b : Box} {s : Point} {x y z : ℝ}

theorem x_eq (M : Mesh) (r : Index) (hb : Valid b) (hd : 0 < (frame M r b).den) (k : Key) :
    (frame M r b).X k = (M.band r.1).sq (coord b.1 k.1) / 1000000 := by
  rw [Frame.X,div_eq_iff (Nat.cast_pos.mpr hd).ne']
  simp only [frame,size,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,num_eq _ _ hb.1]
  push_cast
  ring

theorem y_eq (M : Mesh) (r : Index) (hb : Valid b) (hd : 0 < (frame M r b).den) (k : Key) :
    (frame M r b).Y k = (M.band r.2.1).sq (coord b.2.1 k.2.1) / 1000000 := by
  rw [Frame.Y,div_eq_iff (Nat.cast_pos.mpr hd).ne']
  simp only [frame,size,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,num_eq _ _ hb.2.1]
  push_cast
  ring

theorem z_eq (M : Mesh) (r : Index) (hb : Valid b) (hd : 0 < (frame M r b).den) (k : Key) :
    (frame M r b).Z k = third M r (cornerPt b k) / 1000000 := by
  rw [Frame.Z,div_eq_iff (Nat.cast_pos.mpr hd).ne']
  by_cases he : r.2.2 = M.size
  · have hD : (0:ℝ) < product (M.band r.1) (M.band r.2.1) := by
      apply Nat.cast_pos.mpr
      simp only [frame,beq_iff_eq,if_pos he] at hd
      exact Nat.pos_of_mul_pos_left hd
    simp only [frame,beq_iff_eq,if_pos he,third,Mesh.outside,Outer.third,Outer.cut,Outer.D,plane,
      cornerPt,size]
    push_cast
    rw [num_eq _ _ hb.1,num_eq _ _ hb.2.1]
    unfold coord
    have ha := hb.1.pos
    have hc := hb.2.1.pos
    have ht := hb.2.2.pos
    field_simp
    ring
  · simp only [frame,beq_iff_eq,if_neg he,third,cornerPt,size]
    push_cast
    rw [num_eq _ _ hb.2.2]
    ring

theorem val_prod {p : Point} (hp : InUnit p) (f : Bool → ℝ) (g : Bool → Bool → ℝ) :
    (average hp).val (fun i => f i.2.2 * g i.1 i.2.1) =
      (average hp).val (fun i => f i.2.2) * (average hp).val (fun i => g i.1 i.2.1) := by
  simp only [average,blend,lerp_same]
  unfold lerp
  ring

theorem band_lerp (i : Band) (t a c : ℝ) :
    lerp t (i.sq a) (i.sq c) = i.sq (lerp t a c) :=
  lerp_bilin _ _ _ _ _

theorem val_first (hb : Valid b) (hs : Within b s) (i : Band) :
    (average (local_in hb hs)).val (fun k => i.sq (coord b.1 k.1)) = i.sq s.1 := by
  simp only [average,blend,lerp_same,localPt,band_lerp,rel_lerp _ hb.1]

theorem val_second (hb : Valid b) (hs : Within b s) (i : Band) :
    (average (local_in hb hs)).val (fun k => i.sq (coord b.2.1 k.2.1)) = i.sq s.2.1 := by
  simp only [average,blend,lerp_same,localPt,band_lerp,rel_lerp _ hb.2.1]

theorem val_third (M : Mesh) (r : Index) (hb : Valid b) (hs : Within b s) :
    (average (local_in hb hs)).val (fun k => third M r (cornerPt b k)) = third M r s := by
  let A := average (local_in hb hs)
  by_cases he : r.2.2 = M.size
  · let O := M.outside r.1 r.2.1
    have h0 : A.val (fun i => coord b.2.2 i.2.2) = s.2.2 := by
      simp only [A,average,blend,lerp_same,localPt,rel_lerp _ hb.2.2]
    simp only [third,if_pos he]
    change A.val (fun i => O.third (cornerPt b i)) = O.third s
    unfold Outer.third Outer.cut plane cornerPt
    simp only [A.add,A.const,A.div]
    rw [val_prod (local_in hb hs) (coord b.2.2)
      (fun i j => ((O.i.sum:ℝ)+O.j.sum)*(O.j.sum*O.i.sq (coord b.1 i)+O.i.sum*O.j.sq
        (coord b.2.1 j)) - product O.i O.j * (O.H:ℝ)^2)]
    simp only [A] at h0 ⊢
    simp only [h0,Average.add,Average.const,Average.sub,Average.scale,val_first hb hs,val_second hb hs]
  · simp only [third,if_neg he,cornerPt,average,blend,lerp_same,localPt,band_lerp,rel_lerp _ hb.2.2]

theorem coords (hb : Valid b) (hs : Within b s) (ha : Actual M r s x y z)
    (hd : 0 < (frame M r b).den) :
    let A := average (local_in hb hs)
    let F := frame M r b
    A.val F.X = x^2 ∧ A.val F.Y = y^2 ∧ A.val F.Z = z^2 := by
  have hx : (frame M r b).X = fun k => (M.band r.1).sq (coord b.1 k.1) / 1000000 :=
    funext (x_eq M r hb hd)
  have hy : (frame M r b).Y = fun k => (M.band r.2.1).sq (coord b.2.1 k.2.1) / 1000000 :=
    funext (y_eq M r hb hd)
  have hz : (frame M r b).Z = fun k => third M r (cornerPt b k) / 1000000 :=
    funext (z_eq M r hb hd)
  dsimp only
  rw [hx,hy,hz,Average.div,Average.div,Average.div,val_first hb hs,val_second hb hs,
    val_third M r hb hs,ha.first,ha.second,ha.last]
  unfold radius
  constructor
  · ring
  constructor <;> ring

end LJ.Edge.Tensor
