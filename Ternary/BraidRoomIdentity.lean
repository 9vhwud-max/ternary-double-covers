import Ternary.GroveMacroParameters

/-! Multiplicity and cost of an open substitution at a single live box. -/
namespace Ternary.BraidRoom
open Cycle Lift
set_option maxHeartbeats 9600000
set_option maxRecDepth 9606

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
open ForkRoutes (liftAt)
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
open GroveBulk (Portal)
variable {α β : Type} {m n k r t F A : Nat} {P Q : Floor}
theorem localCount {a p b e u v h m n z i : Nat}
    (s : p+u+2*m=a+2*e) (l : v+2*n=b+2*h) (j : z=p+i) :
    u*b+p*v+2*(m*b+p*n+i*h)=a*b+2*(e*b+z*h) := by
  have q := congrArg (· * b) s
  have w := congrArg (p * ·) l
  simp only [Nat.add_mul,Nat.mul_assoc] at q
  simp only [Nat.mul_add,Nat.mul_left_comm p 2] at w
  rw [j,Nat.add_mul p i]
  omega

theorem cost {e u v h m n z i : Nat}
    (s : u+1+m=1+e) (l : v+n=1+h) (j : 1+i=z) :
    u+v+(m+n+i*h)=1+(e+z*h) := by
  rw [←j,Nat.add_mul,Nat.one_mul]
  omega

end Ternary.BraidRoom
