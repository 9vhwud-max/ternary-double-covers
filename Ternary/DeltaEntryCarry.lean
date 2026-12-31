import Ternary.DeltaUnitsPivot

/-! A retiling in the unchanged part. -/
namespace Ternary.DeltaEntry
open Cycle Lift
set_option maxHeartbeats 10030000
set_option maxRecDepth 10036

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
theorem carry {V : List (Box n)} {p : Box n} (u : Extract V p) :
    Extract (layer main V) (add main p) := by
  obtain ⟨W,e,t⟩ := u
  refine ⟨layer main W,by rw [DeltaRoots.length,DeltaRoots.length,e],?_⟩
  rintro ⟨i,x⟩
  erw [DeltaRoots.count,DeltaRoots.read,DeltaRoots.count,t,Nat.mul_add]

def lift (u : Fits P g) (p : Seat P) : Seat (stair P g u) where
  live := add main p.live
  zone := p.zone.map (old u)
  distinct := DeltaUnits.distinct u p.distinct
  cut := by
    rw [DeltaUnits.rows]
    exact carry p.cut

end Ternary.DeltaEntry
