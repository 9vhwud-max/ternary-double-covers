import Ternary.GroveClassChoose

/-! The local signal increases by a digit on each move. -/
namespace Ternary.GroveStage
open Cycle Lift
set_option maxHeartbeats 9560000
set_option maxRecDepth 9566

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
def Short (F : Nat) (f : α → Nat) (x y : α) :=
  ∃ t : Nat, t<F ∧ f y=f x+t ∧ (t=0 ↔ x=y)

theorem nonzero (D : Room k F) : 0<F :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (D.limited D.root)

theorem short (h : Match D.signal f H) (u : Row D Z H x E)
    (b : Move E x y) : Short F f x y := by
  rcases u with ⟨_,rfl⟩|⟨e,l,rfl,rfl⟩
  · have t : y=x := List.mem_singleton.mp b
    subst y; exact ⟨0,nonzero D,rfl,by simp⟩
  have a : y∈(D.root::Z).map e.key := b
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  refine ⟨D.signal i,D.limited i,GroveRule.motion D.clear (h.shift _ l) i,?_⟩
  rw [D.clear i]
  exact ⟨fun t => congrArg _ t.symm,fun t => e.inj _ _ t.symm⟩

end Ternary.GroveStage
