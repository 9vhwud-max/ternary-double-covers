import Ternary.BraidRoomOpen

/-! Extending a row with no unprocessed slot. -/
namespace Ternary.BraidLine
open Cycle Lift
set_option maxHeartbeats 9610000
set_option maxRecDepth 9616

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
def fixed (Q : Floor) (E : Entry P) (y : Q.Key) : Entry (tensor P Q) :=
  ⟨rect E.extra [y],[],prod E.stop [Q.box y]⟩

theorem full (E : Entry P) (x : P.Key) (Q : Floor) (y : Q.Key) :
    ((x,y)::(fixed Q E y).extra)=rect (x::E.extra) [y] := rfl

theorem stationary (E : Entry P) (x z : P.Key) (Q : Floor) (y w : Q.Key) :
    Move (fixed Q E y) (x,y) (z,w) ↔ Move E x z ∧ w=y := by
  change (z,w)∈rect (x::E.extra) [y] ↔ _
  rw [ForkCells.member,List.mem_singleton]
  rfl

theorem keyList (P Q : Floor) (U : List P.Key) (V : List Q.Key) :
    (rect U V).map (tensor P Q).box=prod (U.map P.box) (V.map Q.box) :=
  ForkBoard.chart _ _ _ _

end Ternary.BraidLine
