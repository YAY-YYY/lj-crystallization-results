import LJ.FarCode

/-! Finite certificates for the global six-dimensional search.
A certificate contains a partition and hints. The proof only uses kernel reduction. -/
namespace LJ.Screen

inductive Axis where
  | x | y | j | m | n | d

def narrow (B : Box) : Box :=
  let l := B.l
  let r := B.r
  let a := min r.x r.y
  let d := min r.d a
  let b := max l.x l.d
  let m := min r.m (r.j+a)
  let n := min r.n (r.j+r.y)
  ⟨⟨b,max l.y l.x,l.j,max l.m (l.j-a),max l.n (l.j-r.y),l.d⟩,
    ⟨a,r.y,min (min (min r.j (m+a)) (n+r.y))
      (min (m+n+d-760384) ((m+n+r.y+d-b+1)/2)),m,n,d⟩⟩

def dead (B : Box) : Bool :=
  let l := B.l
  let r := B.r
  decide (r.x < l.x ∨ r.y < l.y ∨ r.j < l.j ∨ r.m < l.m ∨ r.n < l.n ∨ r.d < l.d ∨
    r.x+r.j < l.m ∨ r.y+r.j < l.n ∨
    2*r.x*(r.y+r.j-l.n) < (l.x+l.j-r.m)*l.d ∨
    2*r.y*(r.x+r.j-l.m) < (l.y+l.j-r.n)*l.d)

def half (B : Box) : Axis → Box × Box
  | .x => let t := (B.l.x+B.r.x)/2
          (⟨B.l,{ B.r with x := t }⟩,⟨{ B.l with x := t },B.r⟩)
  | .y => let t := (B.l.y+B.r.y)/2
          (⟨B.l,{ B.r with y := t }⟩,⟨{ B.l with y := t },B.r⟩)
  | .j => let t := (B.l.j+B.r.j)/2
          (⟨B.l,{ B.r with j := t }⟩,⟨{ B.l with j := t },B.r⟩)
  | .m => let t := (B.l.m+B.r.m)/2
          (⟨B.l,{ B.r with m := t }⟩,⟨{ B.l with m := t },B.r⟩)
  | .n => let t := (B.l.n+B.r.n)/2
          (⟨B.l,{ B.r with n := t }⟩,⟨{ B.l with n := t },B.r⟩)
  | .d => let t := (B.l.d+B.r.d)/2
          (⟨B.l,{ B.r with d := t }⟩,⟨{ B.l with d := t },B.r⟩)

inductive Tree where
  | out
  | test (p : Plan)
  | split (a : Axis) (s t : Tree)

noncomputable def check (m : Nat) : Tree → Box → Bool :=
  Tree.rec (motive := fun _ => Box → Bool)
    (fun B => dead (narrow B))
    (fun p B => leaf m (narrow B) p)
    (fun a _ _ L R B =>
      let b := half (narrow B) a
      L b.1 && R b.2)

inductive Certified (m : Nat) : Box → Prop
  | checked (B : Box) (t : Tree) (h : check m t B = true) : Certified m B
  | glue {B l r : Box} (a : Axis) (h : half (narrow B) a = (l,r))
      (s : Certified m l) (t : Certified m r) : Certified m B

def root (lo hi : Nat) : Box :=
  ⟨⟨793881,lo,760384,760384,760384,0⟩,
    ⟨1166400,hi,2290000,3455000,3455000,1166400⟩⟩

end LJ.Screen
