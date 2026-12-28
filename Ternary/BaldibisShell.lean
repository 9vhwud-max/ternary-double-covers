import Ternary.PoliolimnasLanes

/-! Integer prices on one ternary prism and the three incident planes. -/
namespace Ternary.Baldibis
open Lower Chart
set_option maxHeartbeats 2840000
set_option maxRecDepth 4096

open Poliolimnas
def oddPart (f : Mat) := sq fun i j => f i j%2
def halfPart (f : Mat) := sq fun i j => f i j/2
def fee (f : Mat) (lines : Cube) :=
  oddPart f + 3*sq f + 8*sq (fun i j => line (lines i j))

def front (q : Cube) : Cube := fun j k i => q i j k
def middle (q : Cube) : Cube := fun i k j => q i j k
def oddCube (q : Cube) := box fun i j k => q i j k%2
def halfCube (q : Cube) := box fun i j k => q i j k/2

def Even (f : Mat) (lines : Cube) :=
  ∀ i j, (tri (lines i j)+f i j)%2=0

theorem parity_step (a b c v : Nat) (e : (a+b+c+v)%2=0) :
    v%2≤a%2+b%2+c%2 := by omega

theorem parity (f : Mat) (q : Cube) (r : Even f q) :
    oddPart f ≤ oddCube q :=
  sq_le fun i j => parity_step _ _ _ _ (r i j)

theorem at_front (q : Cube) : oddCube (front q)=oddCube q :=
  box_front (fun i j k => q i j k%2)

theorem at_middle (q : Cube) : oddCube (middle q)=oddCube q :=
  box_middle (fun i j k => q i j k%2)

theorem decompose (q : Cube) : box q=oddCube q+2*halfCube q := by
  have e (i j k : Ltr) : q i j k=q i j k%2+2*(q i j k/2) := (Nat.mod_add_div _ _).symm
  have t : q=(fun i j k => q i j k%2+2*(q i j k/2)) := by funext i j k;exact e i j k
  conv => lhs; rw [t]
  simp only [box,sq_add,sq_mul,add3,mul3,oddCube,halfCube]

theorem shell (q : Cube) (f g h : Mat) (m : box q≤40)
    (a : Even f (front q)) (b : Even g (middle q)) (c : Even h q) :
    fee f (front q)+fee g (middle q)+fee h q ≤
      3*(box q+sq f+sq g+sq h)+6 := by
  have x := parity f _ a
  have y := parity g _ b
  rw [at_front] at x
  rw [at_middle] at y
  have z := parity h _ c
  have v : 4*lanes q≤3*halfCube q+3 := full_line_price q m
  have e := decompose q
  unfold lanes at v
  unfold fee front middle
  omega

end Ternary.Baldibis
