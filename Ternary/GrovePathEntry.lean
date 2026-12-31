import Ternary.GroveJoinLine

/-! Trade data for each key including keys with no active slice. -/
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
structure Entry (P : Floor) where
  extra : List P.Key
  slots : List (Seat P)
  stop : List (Box P.d)

def body (E : Entry P) := boxes E.slots++E.stop

def Move (E : Entry P) (x y : P.Key) := y∈x::E.extra

structure Sound (x : P.Key) (E : Entry P) : Prop where
  distinct : (x::E.extra).Nodup
  inside : ∀ p∈E.slots, ∀ z∈p.zone, Move E x z
  positive : 0<E.slots.length+E.stop.length
  trade : Trade (P.box x) (E.extra.map P.box) (body E)

def quiet (P : Floor) (x : P.Key) : Entry P :=
  ⟨[],[],[P.box x]⟩

theorem silent (P : Floor) (x : P.Key) : Sound x (quiet P x) := by
  exact ⟨by simp [quiet],by simp [quiet],Nat.zero_lt_one,ForkChart.idle _⟩

theorem length (E : Entry P) : (body E).length=E.slots.length+E.stop.length := by
  rw [body,List.length_append,ForkSeat.count]

end Ternary.GrovePath
