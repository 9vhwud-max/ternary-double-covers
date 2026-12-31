import Ternary.DeltaChildTwins

/-! The full trade passes to the adaptively tiled board. -/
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
theorem trade (u : Fits P g) (e : g a=p.live)
    (c : Closed (P.box a) (boxes (p::U)++boxes V)) :
    Closed ((stair P g u).box (old u a)) (boxes (card u U)++boxes (next u p e V)) := by
  obtain ⟨R,m,t⟩ := DeltaList.spare u a
  rw [e] at t
  rw [DeltaUnits.keep,DeltaMaps.live,next,ForkSeat.one,ForkSeat.one,DeltaMaps.live]
  exact DeltaList.two (R:=R) (A:=boxes U) (B:=boxes V) c m t

theorem beginAt : Closed (ForkBoard.unit.box ())
    (boxes [ForkSeat.atKey ForkBoard.unit ()]++boxes []) := by
  exact ⟨[],rfl,fun _ => rfl⟩

end Ternary.DeltaChild
