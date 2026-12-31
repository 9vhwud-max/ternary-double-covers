import Ternary.ForkBlendEight

/-! A five-output exchange with three spare masks. -/
namespace Ternary.ForkBlend
open Cycle Lift
set_option maxHeartbeats 9340000
set_option maxRecDepth 9346

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
open ForkOffer (Closed)
open ForkTrail (weight)

open ForkLetters (Clears Good Modular)
open ForkStocks (Stage Stock)
def output : List (Box 3) :=
  [block 5 3 6, block 5 5 3, block 3 5 5, block 6 3 5, block 6 6 3]

def spare : List (Box 3) := [block 1 2 1, block 2 1 2, block 4 4 4]

theorem fork : Closed (cell 0) output := by
  refine ⟨spare,rfl,?_⟩
  have t : ∀ i j k : Fin 3, hit (cell 0) (i,j,k,())+tally output (i,j,k,())+
      2*tally spare (i,j,k,())=2 := by decide
  rintro ⟨i,j,k,⟨⟩⟩
  exact t i j k

def pitch (i : Fin 8) : Nat :=
  match i.val with
  | 0 => 0
  | 1 => 5
  | 2 => 2
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 4
  | _ => 7

theorem centre : Clears pitch 0 := by unfold Clears; decide

end Ternary.ForkBlend
