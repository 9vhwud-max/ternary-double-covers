import Ternary.GroveBulkPortal

/-! Turning a closed room into a portal of half the branching factor on average. -/
namespace Ternary.GroveBulk
open Cycle Lift
set_option maxHeartbeats 9580000
set_option maxRecDepth 9586

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice)
open GroveLabels (Shift Match column)
open ForkSeat (Seat boxes)
open ForkLetters (Clears Good)
open ForkChart (Trade)
open ForkProof (Room)
variable {F A : Nat} {s : R.Key → Nat} {f : P.Key → Nat}
  {L : List (Slice R P)}
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
theorem build (D : Room k F) (v : 0<k) (t : k=2*A) :
    Nonempty (Portal k F A) := by
  obtain ⟨P,f,H,h,q⟩ := GroveRule.half D.board D.signal
  obtain ⟨Z,d⟩ := GroveJoin.split D.board D.root
  obtain ⟨C,u⟩ := GroveClass.choose D Z H
  exact ⟨⟨P,f,C,fun x => GroveClass.sound v d (u x),
    fun x _ => GroveStage.short h (u x),
    GroveStage.aligned h u,fun x => GroveClass.cap (u x),
    GroveReady.mean h u t q⟩⟩

theorem use_room (D : Room (2*A) F) (p : 0<A) :
    Nonempty (Portal (2*A) F A) :=
  build D (by omega) rfl

end Ternary.GroveBulk
