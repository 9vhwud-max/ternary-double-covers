import Ternary.BraidLineQuiet

/-! Attaching one child entry to the first unprocessed slot. -/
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
def branch (E : Entry P) (p : Seat P) (U : List (Seat P)) (y : Q.Key)
    (V : Entry Q) : Entry (tensor P Q) :=
  ⟨rect E.extra [y]++rect p.zone V.extra,
    liftAt (Q:=Q) U y,prod E.stop [Q.box y]++prod [p.live] (body V)⟩

def attach (E : Entry P) (y : Q.Key) (V : Entry Q) : Entry (tensor P Q) :=
  match E.slots with
  | [] => fixed Q E y
  | p::U => branch E p U y V

theorem quiet (a : E.slots=[]) (y : Q.Key) (V : Entry Q) :
    attach E y V=fixed Q E y := by simp [attach,a]

theorem work (a : E.slots=p::U) (y : Q.Key) (V : Entry Q) :
    attach E y V=branch E p U y V := by simp [attach,a]

theorem reserve (E : Entry P) (p : Seat P) (U : List (Seat P)) (x : P.Key)
    (y : Q.Key) (V : Entry Q) : (x,y)::(branch E p U y V).extra=
      rect (x::E.extra) [y]++rect p.zone V.extra := rfl

end Ternary.BraidLine
