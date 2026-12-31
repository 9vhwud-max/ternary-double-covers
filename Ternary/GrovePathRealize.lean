import Ternary.GrovePathEntry

/-! The elementary entries realized inside one matched slice. -/
namespace Ternary.GrovePath
open Cycle Lift
set_option maxHeartbeats 9540000
set_option maxRecDepth 9546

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
open GroveSum (embed)
def active (D : Room k F) (Z : List D.board.Key) (e : Slice D.board P) :
    Entry P := ⟨Z.map e.key,D.seats.map (embed e),D.rest.map e.box⟩

theorem size (D : Room k F) (Z : List D.board.Key) (e : Slice D.board P) :
    (active D Z e).slots.length=k :=
  (List.length_map _).trans D.arity

theorem sound (D : Room k F) {Z : List D.board.Key}
    (d : (D.root::Z).Perm D.board.keys) (p : 0<k) (e : Slice D.board P) :
    Sound (e.key D.root) (active D Z e) := by
  refine ⟨GroveJoin.full d e,?_,?_,GroveJoin.line D d e⟩
  · intro q h z u
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact GroveJoin.inside d e r _ u
  rw [size]; omega

end Ternary.GrovePath
