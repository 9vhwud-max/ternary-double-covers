import Ternary.GroveSumSeat

/-! Transporting a full list of live seats and its mask identity. -/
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
theorem transport (e : Slice R P) {a : R.Key} {Z : List R.Key}
    {B : List (Box R.d)} (h : Trade (R.box a) (Z.map R.box) B) :
    Trade (P.box (e.key a)) ((Z.map e.key).map P.box) (B.map e.box) := by
  obtain ⟨M,n,q⟩ := h
  refine ⟨M.map e.box,?_,?_⟩
  · rw [List.length_map,List.length_map,GroveSeed.cells,List.length_map]; exact n
  intro x
  rw [GroveSeed.cells,e.cell,e.law,GroveSeed.amount,GroveSeed.amount,GroveSeed.amount]
  have w := congrArg (e.factor x * ·) (q (e.point x))
  simpa only [Nat.mul_add,Nat.mul_left_comm _ 2] using w

theorem output (e : Slice R P) {a : R.Key} {Z : List R.Key}
    {U : List (Seat R)} {B : List (Box R.d)}
    (h : Trade (R.box a) (Z.map R.box) (boxes U++B)) :
    Trade (P.box (e.key a)) ((Z.map e.key).map P.box)
      (boxes (U.map (embed e))++B.map e.box) := by
  rw [list,←List.map_append]
  exact transport e h

end Ternary.GroveSum
