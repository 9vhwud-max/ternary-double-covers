import Ternary.BraidRollClassify

/-! The pending list loses its head and fixes the child key. -/
namespace Ternary.BraidField
open Cycle Lift
set_option maxHeartbeats 9640000
set_option maxRecDepth 9646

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
variable {x z : P.Key} {y w : Q.Key} {E : Entry P} {V : Entry Q}
  {p : Seat P} {U : List (Seat P)}
open BraidLine (fixed branch attach)
def hold (Q : Floor) (y : Q.Key) (p : Seat P) := cross p (atKey Q y)

theorem list (U : List (Seat P)) (Q : Floor) (y : Q.Key) :
    liftAt (Q:=Q) U y=U.map (hold Q y) := by
  induction U with
  | nil => rfl
  | cons p U ih =>
    change hold Q y p::liftAt (Q:=Q) U y=hold Q y p::U.map (hold Q y)
    rw [ih]

theorem tail (E : Entry P) (y : Q.Key) (V : Entry Q) :
    (attach E y V).slots=E.slots.tail.map (hold Q y) := by
  cases j : E.slots with
  | nil => rw [BraidLine.quiet j]; rfl
  | cons p U => rw [BraidLine.work j]; exact list U Q y

theorem length (E : Entry P) (y : Q.Key) (V : Entry Q) :
    (attach E y V).slots.length=E.slots.length-1 := by
  rw [tail,List.length_map,List.length_tail]

end Ternary.BraidField
