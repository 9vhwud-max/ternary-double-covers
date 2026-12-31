import Ternary.GroveReadyMean

/-! The simultaneous physical data over every possible root. -/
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
structure Portal (k F A : Nat) where
  board : Floor
  signal : board.Key → Nat
  rows : board.Key → Entry board
  sound : ∀ x, Sound x (rows x)
  short : ∀ x y, Move (rows x) x y → Short F signal x y
  align : Aligned signal rows
  bound : ∀ x, (rows x).slots.length≤k
  mean : A*board.keys.length≤sumAt (fun x => (rows x).slots.length) board.keys

theorem fit (B : Portal k F A) (x : B.board.Key) (p : Seat B.board)
    (u : p∈(B.rows x).slots) (z : B.board.Key) (h : z∈p.zone) :
    Short F B.signal x z :=
  B.short x z ((B.sound x).inside p u z h)

theorem positive (B : Portal k F A) : 0<F := by
  obtain ⟨x,_⟩ := List.exists_mem_of_length_pos (GroveRule.nonempty B.board)
  obtain ⟨t,m,_⟩ := B.short x x (List.mem_cons_self)
  exact Nat.lt_of_le_of_lt (Nat.zero_le t) m

end Ternary.GroveBulk
