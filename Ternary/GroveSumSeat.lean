import Ternary.GroveRuleDecode

/-! Transporting an extraction to a physical slice. -/
namespace Ternary.GroveSum
open Cycle Lift
set_option maxHeartbeats 9520000
set_option maxRecDepth 9526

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
def embed (e : Slice R P) (p : Seat R) : Seat P where
  live := e.box p.live
  zone := p.zone.map e.key
  distinct := GroveSpine.inject _ p.distinct e.inj
  cut := by
    obtain ⟨C,h,q⟩ := p.cut
    refine ⟨C.map e.box,?_,?_⟩
    · rw [List.length_map,List.length_map,List.length_map]
      rw [List.length_map] at h
      exact h
    intro x
    rw [GroveSeed.cells,GroveSeed.amount,GroveSeed.amount,e.law,q,Nat.mul_add]

theorem list (e : Slice R P) (U : List (Seat R)) :
    boxes (U.map (embed e))=(boxes U).map e.box := by
  unfold boxes
  rw [List.map_map,List.map_map]
  rfl

theorem zone (e : Slice R P) (p : Seat R) :
    (embed e p).zone=p.zone.map e.key := rfl

end Ternary.GroveSum
