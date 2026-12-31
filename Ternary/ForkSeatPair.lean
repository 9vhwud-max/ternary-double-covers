import Ternary.ForkSeatZone

/-! Multiply lists of seats and read their actual boxes. -/
namespace Ternary.ForkSeat
open Cycle Lift
set_option maxHeartbeats 9230000
set_option maxRecDepth 9236

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
variable {P Q : Floor}

def boxes (L : List (Seat P)) := L.map Seat.live

def pair (U : List (Seat P)) (V : List (Seat Q)) :=
  (rect U V).map fun z => cross z.1 z.2

theorem amount (U : List (Seat P)) (V : List (Seat Q)) :
    boxes (pair U V)=prod (boxes U) (boxes V) := by
  unfold boxes pair
  rw [List.map_map]
  exact ForkBoard.chart U V Seat.live Seat.live

theorem lists (U V : List (Seat P)) : boxes (U++V)=boxes U++boxes V :=
  List.map_append

theorem count (U : List (Seat P)) : (boxes U).length=U.length := List.length_map _

theorem one (p : Seat P) (U : List (Seat P)) :
    boxes (p::U)=p.live::boxes U := rfl

end Ternary.ForkSeat
