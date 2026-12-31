import Ternary.ForkSeatPair

/-! Keep the ordinary output explicit in a continuation. -/
namespace Ternary.ForkChart
open Cycle Lift
set_option maxHeartbeats 9240000
set_option maxRecDepth 9246

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
def Trade (a : Box t) (E S : List (Box t)) :=
  ∃ M : List (Box t), S.length+M.length=1+E.length ∧
    ∀ x, tally S x+2*tally M x=hit a x+2*tally E x

theorem idle (a : Box t) : Trade a [] [a] := by
  refine ⟨[],rfl,?_⟩
  intro x; rw [Greyshrike.tally_one]

theorem works {a : Box t} {E S : List (Box t)} {k : Nat}
    (p : Trade a E S) (n : S.length=1+k) : Helmetbird.Works a E k := by
  obtain ⟨M,u,v⟩ := p
  exact ⟨S,M,n,by omega,v⟩

theorem extract {a : Box t} {E : List (Box t)} {k : Nat}
    (h : Helmetbird.Works a E k) : ∃ S, S.length=1+k ∧ Trade a E S := by
  obtain ⟨S,M,n,m,g⟩ := h
  exact ⟨S,n,M,by omega,g⟩

end Ternary.ForkChart
