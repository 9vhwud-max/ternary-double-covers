import Ternary.GroveClassCases

/-! Simultaneous choices and the slot counts. -/
namespace Ternary.GroveClass
open Cycle Lift
set_option maxHeartbeats 9550000
set_option maxRecDepth 9556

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
variable {D : Room k F} {Z : List D.board.Key} {H : List (Slice D.board P)}
  {x : P.Key} {E : Entry P}

theorem choose (D : Room k F) (Z : List D.board.Key) (H : List (Slice D.board P)) :
    ∃ C : P.Key → Entry P, ∀ x, Row D Z H x (C x) :=
  Classical.axiomOfChoice (exists_row D Z H)

theorem cap (u : Row D Z H x E) : E.slots.length≤k := by
  rcases u with ⟨_,rfl⟩|⟨e,_,_,rfl⟩
  · exact Nat.zero_le _
  exact Nat.le_of_eq (GrovePath.size D Z e)

theorem opens (u : Row D Z H x E) (a : x∈column H D.root) : E.slots.length=k := by
  rcases u with ⟨h,_⟩|⟨e,_,_,rfl⟩
  · exact False.elim (h a)
  exact GrovePath.size D Z e

end Ternary.GroveClass
