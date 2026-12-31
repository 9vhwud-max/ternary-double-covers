import Ternary.DeltaListCost

/-! Insert the new seats at the front of the completed list. -/
namespace Ternary.DeltaChild
open Cycle Lift
set_option maxHeartbeats 10070000
set_option maxRecDepth 10076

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
open DeltaMaps (card)
def next (u : Fits P g) (p : Seat P) (e : g a=p.live) (V : List (Seat P)) :=
  DeltaEntry.split u p e false::DeltaEntry.split u p e true::card u V

theorem size (u : Fits P g) (e : g a=p.live) (V : List (Seat P)) :
    (next u p e V).length=V.length+2 := by
  rw [next,List.length_cons,List.length_cons,DeltaMaps.length]

theorem quality (u : Fits P g) (e : g a=p.live) (j : Regular f h p)
    (t : ∀ z∈V, Regular f (h+1) z) :
    ∀ z∈next u p e V, Regular (signal u f h) (h+1) z := by
  intro z l
  simp only [next,List.mem_cons] at l
  rcases l with rfl|rfl|l
  · exact DeltaMaps.branch u e j _
  · exact DeltaMaps.branch u e j _
  exact DeltaMaps.retained u h t z l

end Ternary.DeltaChild
