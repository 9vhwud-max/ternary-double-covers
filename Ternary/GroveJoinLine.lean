import Ternary.GroveJoinTail

/-! Each matched slice takes an entire room into a new board. -/
namespace Ternary.GroveJoin
open Cycle Lift
set_option maxHeartbeats 9530000
set_option maxRecDepth 9536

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
theorem inputs (D : Room k F) {Z : List D.board.Key}
    (d : (D.root::Z).Perm D.board.keys) :
    Trade (D.board.box D.root) (Z.map D.board.box) (boxes D.seats++D.rest) := by
  apply ForkOffer.spend D.closed
  · have t := d.length_eq.trans D.board.len
    rw [List.length_cons] at t
    rw [List.length_map]; omega
  intro x
  have s := List.Perm.sum_nat ((d.map D.board.box).map (fun b => hit b x))
  have u : tally ((D.root::Z).map D.board.box) x=1 := s.trans (D.board.tile x)
  simpa only [tally,List.map_cons,List.sum_cons] using u

theorem line (D : Room k F) {Z : List D.board.Key}
    (d : (D.root::Z).Perm D.board.keys) (e : Slice D.board P) :
    Trade (P.box (e.key D.root)) ((Z.map e.key).map P.box)
      (boxes (D.seats.map (embed e))++D.rest.map e.box) :=
  GroveSum.output e (inputs D d)

end Ternary.GroveJoin
