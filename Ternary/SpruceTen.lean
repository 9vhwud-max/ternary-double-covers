import Ternary.SpruceSignals

/-! Ten entries, indexed by the complementary edge, suffice for all the cuts at once. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


structure Ten where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  i : Nat
  j : Nat

def mass (x : Ten) := x.a+x.b+x.c+x.d+x.e+x.f+x.g+x.h+x.i+x.j

def row0 (x : Ten) : Six := ⟨x.h,x.i,x.j,x.e,x.f,x.g⟩
def row2 (x : Ten) : Six := ⟨x.a,x.d,x.g,x.c,x.f,x.j⟩
def row4 (x : Ten) : Six := ⟨x.h,x.e,x.f,x.b,x.c,x.a⟩
def xhjifeg (x : Ten) : Six := ⟨x.h,x.j,x.i,x.f,x.e,x.g⟩
def row3 (x : Ten) : Six := ⟨x.a,x.d,x.g,x.b,x.e,x.i⟩
def xhfecba (x : Ten) : Six := ⟨x.h,x.f,x.e,x.c,x.b,x.a⟩
def row1 (x : Ten) : Six := ⟨x.h,x.i,x.j,x.b,x.c,x.d⟩
def xagdfcj (x : Ten) : Six := ⟨x.a,x.g,x.d,x.f,x.c,x.j⟩
def xhbcefa (x : Ten) : Six := ⟨x.h,x.b,x.c,x.e,x.f,x.a⟩
def xhjicbd (x : Ten) : Six := ⟨x.h,x.j,x.i,x.c,x.b,x.d⟩
def xagdebi (x : Ten) : Six := ⟨x.a,x.g,x.d,x.e,x.b,x.i⟩
def xhcbfea (x : Ten) : Six := ⟨x.h,x.c,x.b,x.f,x.e,x.a⟩
def xacfbeh (x : Ten) : Six := ⟨x.a,x.c,x.f,x.b,x.e,x.h⟩
def xafcebh (x : Ten) : Six := ⟨x.a,x.f,x.c,x.e,x.b,x.h⟩
def xabecfh (x : Ten) : Six := ⟨x.a,x.b,x.e,x.c,x.f,x.h⟩
def xaebfch (x : Ten) : Six := ⟨x.a,x.e,x.b,x.f,x.c,x.h⟩

def passes (x : Ten) :=
  valid 7 sides (row0 x) &&
  valid 7 sides (row1 x) &&
  valid 7 sides (row2 x) &&
  valid 7 sides (row3 x) &&
  valid 8 centrals (row4 x)

def fails (x : Ten) :=
  friction (row0 x) (row2 x) (row4 x) ||
  friction (xhjifeg x) (row3 x) (xhfecba x) ||
  friction (row1 x) (xagdfcj x) (xhbcefa x) ||
  friction (xhjicbd x) (xagdebi x) (xhcbfea x) ||
  friction (row2 x) (row0 x) (xacfbeh x) ||
  friction (xagdfcj x) (row1 x) (xafcebh x) ||
  friction (row3 x) (xhjifeg x) (xabecfh x) ||
  friction (xagdebi x) (xhjicbd x) (xaebfch x)

def acceptable (x : Ten) := !(mass x == 14) || !passes x || fails x

def ten (L : List (Box 5)) (s i j k l : Fin 5) : Ten :=
  ⟨tri L k l s,
   tri L j l s,
   tri L j k s,
   tri L j k l,
   tri L i l s,
   tri L i k s,
   tri L i k l,
   tri L i j s,
   tri L i j l,
   tri L i j k⟩

variable {L : List (Box 5)} {s i j k l : Fin 5}

theorem ten_sum (L : List (Box 5)) (fr : Five s i j k l) :
    mass (ten L s i j k l) = C L 3 := by
  simp only [mass,ten,tri,C,← total_plus]
  apply congrArg (total L)
  funext b
  have e := five_sum fr (fun t => isPair (axis b t))
  rw [sumI_pairs] at e
  rw [e]
  cases axis b s <;> cases axis b i <;> cases axis b j <;>
    cases axis b k <;> cases axis b l <;> rfl

theorem Net.test (n : Net L s i j k l) : passes (ten L s i j k l)=true ∧
    fails (ten L s i j k l)=false := by
  have a := n.signal.1
  have b := n.flip.signal.1
  have c := n.mirror.signal.1
  have d := n.mirror.flip.signal.1
  have e := n.central.1
  have u0 := n.cross
  have u1 := n.reverse.cross
  have u2 := n.flip.cross
  have u3 := n.flip.reverse.cross
  have u4 := n.mirror.cross
  have u5 := n.mirror.reverse.cross
  have u6 := n.mirror.flip.cross
  have u7 := n.mirror.flip.reverse.cross
  simp only [passes,fails,row0,row2,row4,xhjifeg,row3,xhfecba,row1,xagdfcj,xhbcefa,xhjicbd,xagdebi,xhcbfea,xacfbeh,xafcebh,xabecfh,xaebfch,ten,arm,
    swap12 L j i,swap23 L _ j i,
    swap12 L k i,swap23 L _ k i,
    swap12 L k j,swap23 L _ k j,
    swap12 L l i,swap23 L _ l i,
    swap12 L l j,swap23 L _ l j,
    swap12 L l k,swap23 L _ l k,
    swap12 L s i,swap23 L _ s i,
    swap12 L s j,swap23 L _ s j,
    swap12 L s k,swap23 L _ s k,
    swap23 L _ s l] at a b c d e u0 u1 u2 u3 u4 u5 u6 u7 ⊢
  simp only [a,b,c,d,e,u0,u1,u2,u3,u4,u5,u6,u7]
  exact ⟨rfl,rfl⟩

end Ternary.Spruce
