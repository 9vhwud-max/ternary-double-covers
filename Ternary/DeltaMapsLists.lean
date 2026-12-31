import Ternary.DeltaMapsNew

/-! Transfer of the old seats and their box lists. -/
namespace Ternary.DeltaMaps
open Cycle Lift
set_option maxHeartbeats 10050000
set_option maxRecDepth 10056

open ForkBoard (Floor)
open ForkCut (Extract)
open ForkSeat (Seat boxes)
open ForkOffer (Closed)
open ForkLetters (Clears Good)
open ForkProof (Room)
variable {α : Type} {n h k r s : Nat} {P : Floor}
open DeltaRoots (add layer main extra child flip)
open DeltaShift (Fits Pivot row both decideAt)
variable {a : P.Key} {g : P.Key → Box P.d}
open DeltaUnits (stair old fresh)
variable {f : P.Key → Nat} {p : Seat P}
open DeltaEntry (split)
open DeltaBeam (Regular signal)
variable {U V : List (Seat P)}
def card (u : Fits P g) (V : List (Seat P)) := V.map (DeltaEntry.lift u)

theorem length (u : Fits P g) (V : List (Seat P)) :
    (card u V).length=V.length := List.length_map _

theorem live (u : Fits P g) (V : List (Seat P)) :
    boxes (card u V)=layer main (boxes V) := by
  unfold card boxes layer
  rw [List.map_map,List.map_map]
  rfl

theorem retained (u : Fits P g) (h : Nat) (v : ∀ q∈V, Regular f k q) :
    ∀ z∈card u V, Regular (signal u f h) k z := by
  intro z j
  obtain ⟨x,y,rfl⟩ := List.mem_map.mp j
  exact DeltaBeam.lifted u h (v x y)

end Ternary.DeltaMaps
