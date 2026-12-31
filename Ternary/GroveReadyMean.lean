import Ternary.GroveReadyCount

/-! At least half of all keys have the full branching factor. -/
namespace Ternary.GroveReady
open Cycle Lift
set_option maxHeartbeats 9570000
set_option maxRecDepth 9576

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
open GrovePath (Entry Sound body Move active quiet)
open GroveClass (Row)
variable {D : Room k F} {Z : List D.board.Key} {H : List (Slice D.board P)}
  {x y : P.Key} {E : Entry P}
open GroveStage (Short Aligned)
variable {C : P.Key → Entry P}
theorem lower (h : Match D.signal f H) (u : ∀ x, Row D Z H x (C x)) :
    k*H.length≤sumAt (fun x => (C x).slots.length) P.keys := by
  have j := portion (P:=P) (g:=fun x => (C x).slots.length)
    (h.distinct D.root) (k:=k) (fun x a => GroveClass.opens (u x) a)
  rw [column,List.length_map] at j
  exact j

theorem mean (h : Match D.signal f H) (u : ∀ x, Row D Z H x (C x))
    (t : k=2*A) (m : P.keys.length≤2*H.length) :
    A*P.keys.length≤sumAt (fun x => (C x).slots.length) P.keys := by
  subst k
  apply Nat.le_trans _ (lower h u)
  rw [Nat.mul_assoc,Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ m

end Ternary.GroveReady
