import Ternary.GrovePathRealize

/-! A row for each key, active exactly on the root column. -/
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
def Row (D : Room k F) (Z : List D.board.Key) (L : List (Slice D.board P))
    (x : P.Key) (E : Entry P) :=
  (x∉column L D.root ∧ E=quiet P x) ∨
  ∃ e∈L, x=e.key D.root ∧ E=active D Z e

theorem exists_row (D : Room k F) (Z : List D.board.Key) (L : List (Slice D.board P))
    (x : P.Key) : ∃ E, Row D Z L x E := by
  by_cases h : x∈column L D.root
  · obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
    exact ⟨_,.inr ⟨e,m,rfl,rfl⟩⟩
  exact ⟨_,.inl ⟨h,rfl⟩⟩

theorem sound {D : Room k F} {Z : List D.board.Key} {L : List (Slice D.board P)}
    {x : P.Key} {E : Entry P} (q : 0<k) (d : (D.root::Z).Perm D.board.keys)
    (u : Row D Z L x E) : Sound x E := by
  rcases u with ⟨_,rfl⟩|⟨e,_,rfl,rfl⟩
  · exact GrovePath.silent _ _
  exact GrovePath.sound D d q e

end Ternary.GroveClass
